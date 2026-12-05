module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_41.Reduction
public import Papers.lipics_stacs_2019_41.AvgNegWidth
public import CslibFrontier.Computability.Circuit.Clique
import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.LowerBound
import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Asymptotic
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime Implicants of Clique, Lemma 6.7, and Corollary 6.8 (Section 6)

This module formalizes the prime implicants of `CLIQUE(n, k)` and the average-negation-width
lower bound of Section 6 of Jukna and Lingas (STACS 2019):

- Prime implicants of `Cslib.Circuits.clique n k`: exact characterization, cardinality
  `Nat.choose n k`, and uniform length `Nat.choose k 2`.
- Lemma 6.7 (`lemma_6_7`): Monotone circuit lower bound `2 ^ Ω(√k) / K` for any monotone circuit
  rejecting all `(k - 1)`-colorable graphs and accepting at least a `1 / K`-fraction of `k`-cliques
  (proved by extending the closed-approximator schemes of `CslibFrontier`).
- Corollary 6.8 (`corollary_6_8`): Exponential lower bound `2 ^ Ω(√k)` for DeMorgan circuits of
  average negation width `w = o(√k / log k)` computing `CLIQUE(n, k)` (`k ≤ √n`), via Theorem 1.8.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.BitString.Graph Cslib.Circuits.Clique Finset

/-! ### Prime Implicants of `clique n k` -/

/-- The set of edge indices whose both endpoints lie in a vertex set `s`. -/
noncomputable def cliqueEdgeSet (n : ℕ) (s : Finset (Fin n)) : Finset (Fin (edgeCount n)) :=
  Finset.univ.filter fun i => ((edgeEquiv n).symm i).1.toFinset ⊆ s

theorem indicator_cliqueEdgeSet (n : ℕ) (s : Finset (Fin n)) :
    Term.indicator (cliqueEdgeSet n s) = Clique.ofFinset s := by
  funext i
  simp [Term.indicator_apply, cliqueEdgeSet, Clique.ofFinset]

theorem clique_monotone (n k : ℕ) : Monotone (clique n k) :=
  fun _ _ h => clique_le_clique h

theorem card_cliqueEdgeSet (n : ℕ) (s : Finset (Fin n)) :
    (cliqueEdgeSet n s).card = s.card.choose 2 := by
  classical
  have hbij : (cliqueEdgeSet n s).card = (s.powersetCard 2).card := by
    refine Finset.card_bij
      (fun i _ => ((edgeEquiv n).symm i).1.toFinset)
      (fun i hi => ?_) (fun i₁ _ i₂ _ h => ?_) (fun t ht => ?_)
    · rw [cliqueEdgeSet, Finset.mem_filter] at hi
      rw [Finset.mem_powersetCard]
      exact ⟨hi.2, Sym2.card_toFinset_of_not_isDiag _ ((edgeEquiv n).symm i).2⟩
    · have he : (edgeEquiv n).symm i₁ = (edgeEquiv n).symm i₂ := by
        apply Subtype.ext
        apply Sym2.ext
        intro v
        rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset]
      exact (edgeEquiv n).symm.injective he
    · rw [Finset.mem_powersetCard] at ht
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp ht.2
      refine ⟨edgeEquiv n (edge huv), ?_, ?_⟩
      · simp [cliqueEdgeSet, toFinset_edge, ht.1]
      · simp [toFinset_edge]
  rw [hbij, Finset.card_powersetCard]

theorem cliqueEdgeSet_injOn (n : ℕ) :
    Set.InjOn (cliqueEdgeSet n) {s : Finset (Fin n) | 2 ≤ s.card} := by
  intro s hs t ht hst
  have h1 : Clique.ofFinset s = Clique.ofFinset t := by
    rw [← indicator_cliqueEdgeSet, ← indicator_cliqueEdgeSet, hst]
  have hst' : s ⊆ t :=
    Clique.subset_of_contains_ofFinset hs (h1 ▸ Clique.contains_ofFinset s)
  have hts' : t ⊆ s :=
    Clique.subset_of_contains_ofFinset ht (h1.symm ▸ Clique.contains_ofFinset t)
  exact Finset.Subset.antisymm hst' hts'

theorem primeImplicants_clique {n k : ℕ} (hk : 2 ≤ k) :
    primeImplicants (clique n k) =
      ((Finset.univ : Finset (Fin n)).powersetCard k).image (cliqueEdgeSet n) := by
  classical
  ext p
  rw [mem_primeImplicants, Finset.mem_image]
  constructor
  · rintro ⟨hp, hmin⟩
    simp only [clique, decide_eq_true_eq] at hp
    obtain ⟨s, hscard, hcont⟩ := hp
    have hsub : cliqueEdgeSet n s ⊆ p := by
      intro i hi
      rw [cliqueEdgeSet, Finset.mem_filter] at hi
      have hval := hcont ((edgeEquiv n).symm i) hi.2
      simp only [Equiv.apply_symm_apply, Term.indicator_apply, decide_eq_true_eq] at hval
      exact hval
    have heq : cliqueEdgeSet n s = p := by
      by_contra hne
      have hss : cliqueEdgeSet n s ⊂ p := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      have hf := hmin _ hss
      rw [indicator_cliqueEdgeSet, clique_ofFinset hscard] at hf
      exact Bool.noConfusion hf
    exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hscard⟩, heq⟩
  · rintro ⟨s, hs, rfl⟩
    have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    refine ⟨by rw [indicator_cliqueEdgeSet, clique_ofFinset hscard], fun q hq => ?_⟩
    rw [clique, decide_eq_false_iff_not]
    rintro ⟨t, htcard, hcont⟩
    have hsub_t : cliqueEdgeSet n t ⊆ q := by
      intro i hi
      rw [cliqueEdgeSet, Finset.mem_filter] at hi
      have hval := hcont ((edgeEquiv n).symm i) hi.2
      simp only [Equiv.apply_symm_apply, Term.indicator_apply, decide_eq_true_eq] at hval
      exact hval
    have hcont_s : Contains (ofFinset s) t := fun e he => by
      have hi : edgeEquiv n e ∈ cliqueEdgeSet n t := by simp [cliqueEdgeSet, he]
      have hmem := hq.1 (hsub_t hi)
      rw [cliqueEdgeSet, Finset.mem_filter] at hmem
      simpa using hmem.2
    have hts : t ⊆ s := subset_of_contains_ofFinset (by omega) hcont_s
    have hteq : t = s := Finset.eq_of_subset_of_card_le hts (by omega)
    subst hteq
    exact hq.2 hsub_t

theorem card_primeImplicants_clique {n k : ℕ} (hk : 2 ≤ k) :
    (primeImplicants (clique n k)).card = n.choose k := by
  rw [primeImplicants_clique hk, Finset.card_image_of_injOn]
  · simp
  · intro s hs t ht hst
    have hs' : s.card = k := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs)).2
    have ht' : t.card = k := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp ht)).2
    exact cliqueEdgeSet_injOn n (show 2 ≤ s.card by omega) (show 2 ≤ t.card by omega) hst

theorem card_mem_primeImplicants_clique {n k : ℕ} (hk : 2 ≤ k) {p : Finset (Fin (edgeCount n))}
    (hp : p ∈ primeImplicants (clique n k)) : p.card = k.choose 2 := by
  rw [primeImplicants_clique hk, Finset.mem_image] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  rw [card_cliqueEdgeSet, (Finset.mem_powersetCard.mp hs).2]

/-! ### Lemma 6.7 and Corollary 6.8 (Monotone Approximations & Average Negation Width) -/

section Lemma67

open Cslib.Circuits.Monotone

private theorem closure_positive_errorCost_le {n k r l : ℕ} (op : Monotone.Op) :
    Closure.Positive.errorCost n k r l op ≤ Closure.Positive.errorCap n k r l := by
  cases op <;> simp [Closure.Positive.errorCost]

/-- Generalization of `Closure.nonempty_outputApproximator` to a subset `S_acc` of `k`-cliques:
if a monotone circuit `C` accepts every `k`-set in `S_acc` and
`Closure.Positive.errorCap n k r l * C.size < S_acc.card`, then its closed output approximator
is nonempty. -/
private theorem closure_nonempty_outputApproximator_of_subset {n k r l : ℕ} [Fact (2 ≤ r)]
    (hl : 2 ≤ l) (hlk : l ≤ k)
    {S_acc : Finset (CliqueSet n k)}
    {C : MonotoneCircuit (edgeCount n) 1}
    (hC : ∀ c ∈ S_acc, C.eval Monotone.interpretation (ofFinset c.1) 0 = true)
    (hC' : Closure.Positive.errorCap n k r l * C.size < S_acc.card) :
    (Closure.outputApproximator (r := r) (l := l) C).terms.Nonempty := by
  classical
  let S := Closure.Positive.scheme (n := n) (k := k) (r := r) hl hlk
  have hF : (S.failures S_acc (Closure.outputApproximator (r := r) (l := l) C)
      fun _ => true).card ≤ C.program.cost S.errorCost :=
    S.card_failures_le_cost S_acc C hC
  have hcost : C.program.cost S.errorCost ≤ Closure.Positive.errorCap n k r l * C.size :=
    (C.program.cost_mono fun op => closure_positive_errorCost_le op).trans_eq
      (C.program.cost_const _)
  obtain ⟨c, hcS, hc⟩ : ∃ c ∈ S_acc,
      c ∉ S.failures S_acc (Closure.outputApproximator (r := r) (l := l) C) fun _ => true := by
    by_contra! h
    have := card_le_card fun c hc => h c hc
    omega
  simp only [S.mem_failures, hcS, true_and, not_not] at hc
  obtain ⟨s, hs, -⟩ := Closure.Approximator.decode_eq_true.1 (Bool.eq_true_of_true_le hc)
  exact ⟨s, hs⟩

private theorem closure_card_acceptedColorings_le {n r l g : ℕ} [Fact (2 ≤ r)] (hl : 2 ≤ l)
    {C : MonotoneCircuit (edgeCount n) 1}
    (hC : ∀ c : Fin n → Fin g, C.eval Monotone.interpretation (ofColoring c) 0 = false) :
    (Monotone.Negative.acceptedColorings g
        (Closure.outputApproximator (r := r) (l := l) C).terms).card ≤
      Closure.Negative.errorCap n g r l * C.size := by
  classical
  let S := Closure.Negative.scheme (n := n) (g := g) (r := r) hl
  refine (card_le_card fun c hc => ?_).trans
    ((S.card_failures_le_cost univ C (target := fun _ => false) fun c _ => hC c).trans_eq
      (C.program.cost_const _))
  rw [S.mem_failures]
  refine ⟨mem_univ _, ?_⟩
  have : (C.eval Closure.Approximator.interpretation Closure.Approximator.input 0 :
      Closure.Approximator n r l).decode (ofColoring c) = true :=
    Closure.Approximator.decode_eq_true.2 (mem_filter.1 hc).2
  rw [this]
  change ¬(true ≤ false)
  decide

private theorem closure_positive_budget {n k r l t q : ℕ} (hr : 2 ≤ r) (hlk : l ≤ k) (hq : 1 ≤ q)
    (hn : q * (r - 1) * k ≤ n) (ht : 2 * l * t < q ^ (l / 2 + 1)) :
    Closure.Positive.errorCap n k r l * t < n.choose k := by
  have hq' : 1 ≤ q * (r - 1) := Nat.mul_pos hq (by omega)
  have hsum : q ^ (l / 2 + 1) * ∑ j ∈ Icc (l / 2 + 1) l, (r - 1) ^ j * (n - j).choose (k - j) ≤
      l * n.choose k := by
    rw [mul_sum]
    calc ∑ j ∈ Icc (l / 2 + 1) l, q ^ (l / 2 + 1) * ((r - 1) ^ j * (n - j).choose (k - j))
        ≤ ∑ _j ∈ Icc (l / 2 + 1) l, n.choose k := sum_le_sum fun j hj => by
          obtain ⟨hj₁, hj₂⟩ := mem_Icc.1 hj
          calc q ^ (l / 2 + 1) * ((r - 1) ^ j * (n - j).choose (k - j))
              ≤ q ^ j * ((r - 1) ^ j * (n - j).choose (k - j)) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq hj₁)
            _ = (q * (r - 1)) ^ j * (n - j).choose (k - j) := by rw [mul_pow]; ring
            _ ≤ n.choose k := Nat.pow_mul_choose_sub_le_choose hq' (hj₂.trans hlk) hn
      _ ≤ l * n.choose k := by
        rw [sum_const, smul_eq_mul, Nat.card_Icc]
        exact Nat.mul_le_mul_right _ (by omega)
  refine Nat.lt_of_mul_lt_mul_left (a := q ^ (l / 2 + 1)) ?_
  calc q ^ (l / 2 + 1) * (Closure.Positive.errorCap n k r l * t)
      = (q ^ (l / 2 + 1) * ∑ j ∈ Icc (l / 2 + 1) l, (r - 1) ^ j * (n - j).choose (k - j)) *
          (2 * t) := by rw [Closure.Positive.errorCap]; ring
    _ ≤ l * n.choose k * (2 * t) := Nat.mul_le_mul_right _ hsum
    _ = (2 * l * t) * n.choose k := by ring
    _ < q ^ (l / 2 + 1) * n.choose k :=
        Nat.mul_lt_mul_of_pos_right ht (Nat.choose_pos ((Nat.le_mul_of_pos_left k hq').trans hn))

private theorem closure_negative_budget {n g r l t : ℕ} (hl : 1 ≤ l) (hg : 2 * l ^ 2 ≤ g)
    (hrn : r ≤ n) (ht : 2 * (Closure.smallSets n l).card * t < 2 ^ r) :
    2 * Closure.Negative.errorCap n g r l * t < g ^ n := by
  have hgpos : 0 < g := by have := one_le_pow₀ (n := 2) hl; omega
  calc 2 * Closure.Negative.errorCap n g r l * t
      = (2 * (Closure.smallSets n l).card * t) * ((l ^ 2) ^ r * g ^ (n - r)) := by
        simp only [Closure.Negative.errorCap, Monotone.Negative.pluckErrorCap]; ring
    _ < 2 ^ r * ((l ^ 2) ^ r * g ^ (n - r)) := Nat.mul_lt_mul_of_pos_right ht (by positivity)
    _ = (2 * l ^ 2) ^ r * g ^ (n - r) := by rw [mul_pow]; ring
    _ ≤ g ^ r * g ^ (n - r) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg r)
    _ = g ^ n := by rw [← pow_add, Nat.add_sub_cancel' hrn]

private theorem two_mul_mul_two_pow_lt' (l : ℕ) : 2 * l * 2 ^ l < 8 ^ (l / 2 + 1) := by
  have hl : l ≤ 2 * (l / 2) + 1 := by omega
  have ha : l / 2 + 1 ≤ 2 ^ (l / 2) := Nat.lt_two_pow_self
  calc 2 * l * 2 ^ l ≤ 2 * (2 * (l / 2) + 1) * 2 ^ (2 * (l / 2) + 1) := by gcongr
    _ < 4 * 2 ^ (l / 2) * 2 ^ (2 * (l / 2) + 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = 8 ^ (l / 2 + 1) := by rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul]; ring

/-- Helper: `4 * (log₂ n + 3) ≤ n^(1/4)` for `n ≥ 2^36`. -/
private theorem four_mul_log_add_three_le_fourth_root {n : ℕ} (hn : 2 ^ 36 ≤ n) :
    4 * (Nat.log 2 n + 3) ≤ n.sqrt.sqrt := by
  set a := n.sqrt.sqrt
  have ha : 512 ≤ a := Nat.le_sqrt.2 (Nat.le_sqrt.2 (le_trans (by norm_num) hn))
  have hc : 9 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num) ha)
  have hlog : Nat.log 2 n < 4 * (Nat.log 2 a + 1) := by
    refine Nat.log_lt_of_lt_pow (by omega) ?_
    have h1 : n.sqrt + 1 ≤ (a + 1) ^ 2 := by
      have hlt : n.sqrt < (a + 1) ^ 2 := by
        simpa [a, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n.sqrt
      omega
    calc n < (n.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' n
      _ ≤ ((a + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ ((2 ^ (Nat.log 2 a + 1)) ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) a) 2) 2
      _ = 2 ^ (4 * (Nat.log 2 a + 1)) := by rw [← pow_mul, ← pow_mul]; ring_nf
  have hlin : ∀ c : ℕ, 9 ≤ c → 16 * c + 28 ≤ 2 ^ c := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => norm_num
    | succ c _ ih => rw [pow_succ]; omega
  have hpow := (hlin _ hc).trans (Nat.pow_log_le_self 2 (by omega))
  omega

/-- Lemma 6.7 (Section 6): For `n ≥ 2^36`, `16 ≤ k ≤ √n`, and `K ≥ 1`, any monotone circuit `C`
rejecting all `(k - 1)`-colorable graphs and accepting at least `(n.choose k) / K` of the
`k`-cliques has size strictly greater than `2 ^ (⌊√k⌋ / 2) / K`. -/
theorem lemma_6_7 {n k : ℕ} {K : ℝ} (hn : 2 ^ 36 ≤ n) (hk16 : 16 ≤ k) (hkn : k ≤ n.sqrt)
    (hK : 1 ≤ K) {C : MonotoneCircuit (edgeCount n) 1}
    (hneg : ∀ c : Fin n → Fin (k - 1),
      C.eval Monotone.interpretation (ofColoring c) 0 = false)
    (hpos : (n.choose k : ℝ) / K ≤
      ((Finset.univ.filter fun c : CliqueSet n k =>
          C.eval Monotone.interpretation (ofFinset c.1) 0 = true).card : ℝ)) :
    ((2 : ℝ) ^ (k.sqrt / 2)) / K < (C.size : ℝ) := by
  classical
  set l := k.sqrt / 2
  have hl : 2 ≤ l := by
    have : 4 ≤ k.sqrt := Nat.le_sqrt.2 (by omega)
    omega
  have hg : 2 * l ^ 2 ≤ k - 1 := by
    have hsq : k.sqrt ^ 2 ≤ k := Nat.sqrt_le' k
    have h2 : 2 * (k.sqrt / 2) ^ 2 * 2 = (2 * (k.sqrt / 2)) ^ 2 := by ring
    have h3 : (2 * (k.sqrt / 2)) ^ 2 ≤ k :=
      (Nat.pow_le_pow_left (Nat.mul_div_le k.sqrt 2) 2).trans hsq
    dsimp only [l]
    omega
  have hlk : l ≤ k := by have := Nat.le_self_pow two_ne_zero l; omega
  set r := l * (Nat.log 2 n + 2) + 2
  have hr2 : 2 ≤ r := by omega
  have : Fact (2 ≤ r) := ⟨hr2⟩
  have hn_cond : 8 * (r - 1) * k ≤ n := by
    have hlog := four_mul_log_add_three_le_fourth_root hn
    have hksq : k.sqrt ≤ n.sqrt.sqrt := Nat.sqrt_le_sqrt hkn
    have h8l : 8 * l ≤ 4 * k.sqrt := by omega
    have hr1 : r - 1 ≤ l * (Nat.log 2 n + 3) := by
      have hreq : r - 1 = l * (Nat.log 2 n + 2) + 1 := by omega
      rw [hreq]
      nlinarith
    have hsq2 : n.sqrt.sqrt * n.sqrt.sqrt ≤ n.sqrt := by
      simpa [pow_two] using Nat.sqrt_le' n.sqrt
    have hsq3 : n.sqrt * n.sqrt ≤ n := by
      simpa [pow_two] using Nat.sqrt_le' n
    calc 8 * (r - 1) * k
        ≤ 8 * (l * (Nat.log 2 n + 3)) * k := by gcongr
      _ = (8 * l) * (Nat.log 2 n + 3) * k := by ring
      _ ≤ (4 * k.sqrt) * (Nat.log 2 n + 3) * k := by gcongr
      _ = k.sqrt * (4 * (Nat.log 2 n + 3)) * k := by ring
      _ ≤ n.sqrt.sqrt * n.sqrt.sqrt * n.sqrt := by gcongr
      _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ hsq2
      _ ≤ n := hsq3
  have hrn : r ≤ n := by
    have : r ≤ 8 * (r - 1) := by omega
    exact this.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hn_cond)
  -- Budget checks at `t = 2 ^ l`
  have hpos_bud : Closure.Positive.errorCap n k r l * 2 ^ l < n.choose k :=
    closure_positive_budget (q := 8) hr2 hlk (by norm_num) hn_cond (two_mul_mul_two_pow_lt' l)
  have hneg_bud : 2 * Closure.Negative.errorCap n (k - 1) r l * 2 ^ l < (k - 1) ^ n := by
    have hb : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    refine closure_negative_budget (by omega) hg hrn ?_
    calc 2 * (Closure.smallSets n l).card * 2 ^ l
        ≤ 2 * (2 ^ (Nat.log 2 n + 1)) ^ l * 2 ^ l := by
          gcongr
          exact (Closure.card_smallSets_le n l).trans (Nat.pow_le_pow_left hb l)
      _ = 2 ^ (l * (Nat.log 2 n + 1) + l + 1) := by rw [← pow_mul]; ring
      _ < 2 ^ r := by
          refine Nat.pow_lt_pow_right (by norm_num) ?_
          dsimp only [r]; ring_nf; omega
  -- Contradiction if `C.size ≤ 2^l / K`
  by_contra hle
  push Not at hle
  have hKpos : 0 < K := by linarith
  have hKC : (C.size : ℝ) * K ≤ (2 : ℝ) ^ l := (le_div_iff₀ hKpos).mp hle
  have hC_le_pow : C.size ≤ 2 ^ l := by
    have h1 : (C.size : ℝ) ≤ (2 : ℝ) ^ l := by nlinarith
    exact_mod_cast h1
  set S_acc := Finset.univ.filter fun c : CliqueSet n k =>
    C.eval Monotone.interpretation (ofFinset c.1) 0 = true
  have hpos_lt : Closure.Positive.errorCap n k r l * C.size < S_acc.card := by
    have h1 : (Closure.Positive.errorCap n k r l : ℝ) * ((C.size : ℝ) * K) < (n.choose k : ℝ) := by
      calc (Closure.Positive.errorCap n k r l : ℝ) * ((C.size : ℝ) * K)
          ≤ (Closure.Positive.errorCap n k r l : ℝ) * ((2 : ℝ) ^ l) := by
            gcongr
        _ < (n.choose k : ℝ) := by exact_mod_cast hpos_bud
    have h2 : (Closure.Positive.errorCap n k r l : ℝ) * (C.size : ℝ) < (n.choose k : ℝ) / K := by
      rw [lt_div_iff₀ hKpos]; linarith
    have h3 : (Closure.Positive.errorCap n k r l : ℝ) * (C.size : ℝ) < (S_acc.card : ℝ) :=
      h2.trans_le hpos
    exact_mod_cast h3
  have hne := closure_nonempty_outputApproximator_of_subset (r := r) (l := l) hl hlk
    (fun c hc => (Finset.mem_filter.mp hc).2) hpos_lt
  have hhalf := Monotone.Negative.half_le_card_acceptedColorings (r := k - 1) (by omega) hg
    (Closure.outputApproximator (r := r) (l := l) C).card_le_of_mem hne
  have hneg_le : (k - 1) ^ n ≤ 2 * Closure.Negative.errorCap n (k - 1) r l * C.size := by
    calc (k - 1) ^ n
        ≤ 2 * (Monotone.Negative.acceptedColorings (k - 1)
            (Closure.outputApproximator (r := r) (l := l) C).terms).card := hhalf
      _ ≤ 2 * (Closure.Negative.errorCap n (k - 1) r l * C.size) :=
          Nat.mul_le_mul_left 2 (closure_card_acceptedColorings_le hl hneg)
      _ = 2 * Closure.Negative.errorCap n (k - 1) r l * C.size := (Nat.mul_assoc _ _ _).symm
  have hneg_lt : 2 * Closure.Negative.errorCap n (k - 1) r l * C.size < (k - 1) ^ n :=
    (Nat.mul_le_mul_left _ hC_le_pow).trans_lt hneg_bud
  omega

/-- Corollary 6.8 (Section 6): Let `f = CLIQUE(n, k)` with `n ≥ 2^36`, `16 ≤ k ≤ √n`.
Every DeMorgan circuit `C` computing `f` with average negation width at most `w ≥ 1` where
`4 * w * (Nat.log 2 k + 1) ≤ k.sqrt / 4` (i.e., `w = o(√k / log k)`) has size strictly greater
than `2 ^ (⌊√k⌋ / 4) / 8 = 2 ^ Ω(√k)`. -/
theorem corollary_6_8 {n k w : ℕ} (hn : 2 ^ 36 ≤ n) (hk16 : 16 ≤ k) (hkn : k ≤ n.sqrt)
    (hw : 1 ≤ w) (hw_small : 4 * w * (Nat.log 2 k + 1) ≤ k.sqrt / 4)
    {C : DeMorganCircuit (edgeCount n) 1} (hC : C.ComputesBool (clique n k))
    (havg : C.avgNegWidth (clique n k) ≤ (w : ℝ)) :
    (2 : ℝ) ^ (k.sqrt / 4) / 8 < (C.size : ℝ) := by
  classical
  have hf : Monotone (clique n k) := clique_monotone n k
  have hm : 2 ≤ k.choose 2 := by
    have h16 : 2 ≤ (16 : ℕ).choose 2 := by decide
    have hle : (16 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hk16
    omega
  have hplen : ∀ p ∈ primeImplicants (clique n k), p.card ≤ k.choose 2 := fun p hp =>
    (card_mem_primeImplicants_clique (by omega) hp).le
  obtain ⟨Y, hle, hsz, _, hacc⟩ := theorem_1_8 hf hC hm hw hplen havg
  set M := monotoneSubcircuit C Y
  set K : ℝ := 8 * (min ((k.choose 2) ^ (2 * w)) ((2 * w) ^ (k.choose 2)) : ℕ)
  have hmin_pos : 1 ≤ min ((k.choose 2) ^ (2 * w)) ((2 * w) ^ (k.choose 2)) :=
    le_min (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (min ((k.choose 2) ^ (2 * w)) ((2 * w) ^ (k.choose 2)) : ℕ) := by
      exact_mod_cast hmin_pos
    dsimp only [K]; linarith
  have hMneg : ∀ c : Fin n → Fin (k - 1),
      M.eval Monotone.interpretation (ofColoring c) 0 = false := by
    intro c
    have h1 := hle (ofColoring c)
    rw [clique_ofColoring (by omega) c] at h1
    exact Bool.eq_false_iff.mpr (fun h => by rw [h] at h1; revert h1; decide)
  -- Relate accepted prime implicants to accepted `k`-cliques
  have hcard_eq :
      ((primeImplicants (clique n k)).filter fun p =>
        M.eval Monotone.interpretation (Term.indicator p) 0 = true).card ≤
      (Finset.univ.filter fun c : CliqueSet n k =>
        M.eval Monotone.interpretation (ofFinset c.1) 0 = true).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => if h : ∃ c : CliqueSet n k, cliqueEdgeSet n c.1 = p then Classical.choose h
        else ⟨Finset.univ.filter (fun i : Fin n => i.1 < k), by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hkn' : k ≤ n := hkn.trans (Nat.sqrt_le_self n)
          have heq : (Finset.univ.filter fun i : Fin n => i.1 < k).card =
              (Finset.range k).card := by
            refine Finset.card_bij (fun i _ => i.1) (fun i hi => by
              rw [Finset.mem_range]; exact (Finset.mem_filter.mp hi).2)
              (fun a _ b _ h => Fin.ext h) (fun m hm => ?_)
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
          rw [heq, Finset.card_range]⟩)
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hp' := hp.1
      rw [primeImplicants_clique (by omega), Finset.mem_image] at hp'
      obtain ⟨s, hs, rfl⟩ := hp'
      have hex : ∃ c : CliqueSet n k, cliqueEdgeSet n c.1 = cliqueEdgeSet n s :=
        ⟨⟨s, hs⟩, rfl⟩
      simp only [hex, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hch := Classical.choose_spec hex
      rw [← indicator_cliqueEdgeSet, hch]
      exact hp.2
    · rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hp₁' := hp₁.1; have hp₂' := hp₂.1
      rw [primeImplicants_clique (by omega), Finset.mem_image] at hp₁' hp₂'
      obtain ⟨s₁, hs₁, rfl⟩ := hp₁'
      obtain ⟨s₂, hs₂, rfl⟩ := hp₂'
      have hex₁ : ∃ c : CliqueSet n k, cliqueEdgeSet n c.1 = cliqueEdgeSet n s₁ := ⟨⟨s₁, hs₁⟩, rfl⟩
      have hex₂ : ∃ c : CliqueSet n k, cliqueEdgeSet n c.1 = cliqueEdgeSet n s₂ := ⟨⟨s₂, hs₂⟩, rfl⟩
      simp only [hex₁, hex₂, ↓reduceDIte] at heq
      rw [← Classical.choose_spec hex₁, heq, Classical.choose_spec hex₂]
  have hMpos : (n.choose k : ℝ) / K ≤
      ((Finset.univ.filter fun c : CliqueSet n k =>
        M.eval Monotone.interpretation (ofFinset c.1) 0 = true).card : ℝ) := by
    rw [← card_primeImplicants_clique (n := n) (k := k) (by omega)]
    exact hacc.trans (by exact_mod_cast hcard_eq)
  have hMlb := lemma_6_7 hn hk16 hkn hK1 hMneg hMpos
  -- Show `1 ≤ C.size` (since `n.choose k ≥ 2`) and bound `K ≤ 8 * 2 ^ (k.sqrt / 4)`
  have hcard_ge2 : 2 ≤ (primeImplicants (clique n k)).card := by
    rw [card_primeImplicants_clique (by omega)]
    have hn_big : k + 1 ≤ n := by
      have hsq : 2 * n.sqrt ≤ n := by
        have : 4 ≤ n.sqrt := Nat.le_sqrt.2 (by omega)
        have hsq2 : n.sqrt * n.sqrt ≤ n := by simpa [pow_two] using Nat.sqrt_le' n
        nlinarith
      omega
    calc 2 ≤ k + 1 := by omega
      _ = (k + 1).choose k := (Nat.choose_succ_self_right k).symm
      _ ≤ n.choose k := Nat.choose_le_choose k hn_big
  have hC1 : 1 ≤ C.size := (one_le_size_and_depth_of_two_le_card_pi hf hC hcard_ge2).1
  have hMsz : (M.size : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hsz hC1
  have hK_le : K ≤ 8 * (2 : ℝ) ^ (k.sqrt / 4) := by
    have hch_le : k.choose 2 ≤ k ^ 2 := by
      calc k.choose 2 = k * (k - 1) / 2 := Nat.choose_two_right k
        _ ≤ k * k := (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
        _ = k ^ 2 := (pow_two k).symm
    have hk_pow : k ≤ 2 ^ (Nat.log 2 k + 1) := (Nat.lt_pow_succ_log_self (by norm_num) k).le
    have hmin_le : min ((k.choose 2) ^ (2 * w)) ((2 * w) ^ (k.choose 2)) ≤ 2 ^ (k.sqrt / 4) := by
      calc min ((k.choose 2) ^ (2 * w)) ((2 * w) ^ (k.choose 2))
          ≤ (k.choose 2) ^ (2 * w) := min_le_left _ _
        _ ≤ (k ^ 2) ^ (2 * w) := Nat.pow_le_pow_left hch_le _
        _ = k ^ (4 * w) := by rw [← pow_mul]; ring_nf
        _ ≤ (2 ^ (Nat.log 2 k + 1)) ^ (4 * w) := Nat.pow_le_pow_left hk_pow _
        _ = 2 ^ (4 * w * (Nat.log 2 k + 1)) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (k.sqrt / 4) := Nat.pow_le_pow_right (by norm_num) hw_small
    have hminR : ((min ((k.choose 2) ^ (2 * w)) ((2 * w) ^ (k.choose 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (k.sqrt / 4) := by
      calc ((min ((k.choose 2) ^ (2 * w)) ((2 * w) ^ (k.choose 2)) : ℕ) : ℝ)
          ≤ ((2 ^ (k.sqrt / 4) : ℕ) : ℝ) := Nat.cast_le.mpr hmin_le
        _ = (2 : ℝ) ^ (k.sqrt / 4) := by push_cast; rfl
    dsimp only [K]; linarith
  have hhalf_sub : k.sqrt / 4 + k.sqrt / 4 ≤ k.sqrt / 2 := by omega
  have hpow_split : (2 : ℝ) ^ (k.sqrt / 4) * (2 : ℝ) ^ (k.sqrt / 4) ≤ (2 : ℝ) ^ (k.sqrt / 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hhalf_sub
  have hdiv_ge : (2 : ℝ) ^ (k.sqrt / 4) / 8 ≤ (2 : ℝ) ^ (k.sqrt / 2) / K := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    calc (2 : ℝ) ^ (k.sqrt / 4) * K
        ≤ (2 : ℝ) ^ (k.sqrt / 4) * (8 * (2 : ℝ) ^ (k.sqrt / 4)) := by gcongr
      _ = ((2 : ℝ) ^ (k.sqrt / 4) * (2 : ℝ) ^ (k.sqrt / 4)) * 8 := by ring
      _ ≤ (2 : ℝ) ^ (k.sqrt / 2) * 8 := by gcongr
  exact hdiv_ge.trans_lt (hMlb.trans_le hMsz)

end Lemma67

end Papers.lipics_stacs_2019_41
