module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ganesa Moorthy, "Novel Approach to
   Infinite Products Using Multiplicative Modulus Function", arXiv:1912.03410 (v1),
   https://arxiv.org/abs/1912.03410v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Basic

/-!
# Infinite Products and the Multiplicative Modulus Function

This module formalizes Sections 1 and 2 of C. Ganesa Moorthy, *Novel Approach to Infinite
Products Using Multiplicative Modulus Function* (`arXiv:1912.03410v1`):

- Sequential convergence of infinite products with positive factors (`HasSeqProd`,
  `SeqMultipliable`, `seqProd`), excluding `0` and `+∞`.
- Necessary condition `a n → 1`, the Cauchy criterion for infinite products, and convergence of
  interleaved and bounded-gap block subproducts.
- The multiplicative modulus function `|x|_× = max x x⁻¹` on `(0, ∞)`, its submultiplicativity,
  power identities, and multiplicative positive/negative parts.
- `m`-absolute convergence (`MAbsMultipliable`) and weighted geometric means of convergent
  positive sequences.

## Main declarations

- `Papers.arxiv_1912_03410.partialProd`: finite partial product
  `∏ k ∈ Finset.range (n + 1), a k`.
- `Papers.arxiv_1912_03410.HasSeqProd`: convergence of `partialProd a` to a positive limit `p`.
- `Papers.arxiv_1912_03410.SeqMultipliable`: existence of a positive sequential product limit.
- `Papers.arxiv_1912_03410.seqProd`: value of a convergent positive infinite product.
- `Papers.arxiv_1912_03410.hasSeqProd_iff_cauchy`: Cauchy criterion for positive infinite
  products.
- `Papers.arxiv_1912_03410.mulModulus`: multiplicative modulus `max x x⁻¹`.
- `Papers.arxiv_1912_03410.mulPosPart`, `Papers.arxiv_1912_03410.mulNegPart`: multiplicative
  positive and negative parts of `x > 0`.
- `Papers.arxiv_1912_03410.MAbsMultipliable`: `m`-absolute convergence of an infinite product.
- `Papers.arxiv_1912_03410.tendsto_weighted_geom_mean`: convergence of weighted geometric means.

## Source correspondence

- `main.tex`, Section 1 (Definition 1.1, Remark 1.2, Theorem 1.3,
  Remark 1.4) and Section 2 (Definition 2.1, Lemma 2.2, Definition 2.3, Lemma 2.4, Lemma 2.5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1912_03410

open Filter Finset
open scoped Topology

/-! ### Section 1: Sequential Infinite Products and the Cauchy Criterion -/

/-- The `n`-th partial product `∏_{k=0}^n a_k` of a real sequence `a`. -/
@[expose] def partialProd (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), a k

lemma partialProd_def (a : ℕ → ℝ) (n : ℕ) :
    partialProd a n = ∏ k ∈ Finset.range (n + 1), a k :=
  rfl

@[simp]
lemma partialProd_zero (a : ℕ → ℝ) : partialProd a 0 = a 0 := by
  simp [partialProd]

@[simp]
lemma partialProd_succ (a : ℕ → ℝ) (n : ℕ) :
    partialProd a (n + 1) = partialProd a n * a (n + 1) := by
  simp [partialProd, Finset.prod_range_succ]

lemma partialProd_pos {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (n : ℕ) : 0 < partialProd a n :=
  Finset.prod_pos fun k _ ↦ ha k

lemma partialProd_ne_zero {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (n : ℕ) : partialProd a n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ ha k

lemma partialProd_div_partialProd {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) {m n : ℕ} (hmn : m < n) :
    partialProd a n / partialProd a m = ∏ k ∈ Finset.Icc (m + 1) n, a k := by
  have hsplit : Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Icc (m + 1) n := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
    omega
  have hprod : partialProd a n = partialProd a m * ∏ k ∈ Finset.Icc (m + 1) n, a k := by
    rw [partialProd_def, hsplit, Finset.prod_union hdisj, ← partialProd_def]
  rw [hprod, mul_div_cancel_left₀ _ (partialProd_ne_zero ha m)]

lemma partialProd_mul (a b : ℕ → ℝ) (n : ℕ) :
    partialProd (fun k ↦ a k * b k) n = partialProd a n * partialProd b n := by
  simp [partialProd, Finset.prod_mul_distrib]

lemma partialProd_inv (a : ℕ → ℝ) (n : ℕ) :
    partialProd (fun k ↦ (a k)⁻¹) n = (partialProd a n)⁻¹ := by
  simp [partialProd, Finset.prod_inv_distrib]

lemma partialProd_rpow {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (r : ℝ) (n : ℕ) :
    partialProd (fun k ↦ a k ^ r) n = partialProd a n ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialProd_succ, partialProd_succ, ih,
      Real.mul_rpow (partialProd_pos_of_nonneg ha n) (ha (n + 1))]
where
  partialProd_pos_of_nonneg (ha : ∀ n, 0 ≤ a n) (n : ℕ) : 0 ≤ partialProd a n :=
    Finset.prod_nonneg fun k _ ↦ ha k

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih hs0 hsg) (Finset.prod_nonneg hs0) (le_trans ha0 hag)

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using finset_prod_le_prod_nonneg s (fun _ _ ↦ zero_le_one) hf

/-- An infinite product `∏_{n=0}^∞ a_n` of positive real numbers converges sequentially to `p > 0`
if its partial products converge to `p` as `n → ∞`. Limits `0` and `+∞` are excluded. -/
@[expose] def HasSeqProd (a : ℕ → ℝ) (p : ℝ) : Prop :=
  (∀ n, 0 < a n) ∧ 0 < p ∧ Tendsto (partialProd a) atTop (𝓝 p)

lemma hasSeqProd_def (a : ℕ → ℝ) (p : ℝ) :
    HasSeqProd a p ↔ (∀ n, 0 < a n) ∧ 0 < p ∧ Tendsto (partialProd a) atTop (𝓝 p) :=
  Iff.rfl

/-- An infinite product of positive real numbers is sequentially convergent if it converges to some
positive real limit. -/
@[expose] def SeqMultipliable (a : ℕ → ℝ) : Prop :=
  ∃ p, HasSeqProd a p

lemma seqMultipliable_def (a : ℕ → ℝ) :
    SeqMultipliable a ↔ ∃ p, HasSeqProd a p :=
  Iff.rfl

/-- The value of a sequentially convergent infinite product of positive reals (defaulting to `1`
when not sequentially convergent). -/
@[expose] noncomputable def seqProd (a : ℕ → ℝ) : ℝ := by
  classical
  exact if h : SeqMultipliable a then Classical.choose h else 1

lemma seqProd_def (a : ℕ → ℝ) :
    seqProd a = by classical exact if h : SeqMultipliable a then Classical.choose h else 1 :=
  rfl

lemma HasSeqProd.pos_terms {a : ℕ → ℝ} {p : ℝ} (h : HasSeqProd a p) (n : ℕ) : 0 < a n :=
  h.1 n

lemma HasSeqProd.pos_limit {a : ℕ → ℝ} {p : ℝ} (h : HasSeqProd a p) : 0 < p :=
  h.2.1

lemma HasSeqProd.tendsto {a : ℕ → ℝ} {p : ℝ} (h : HasSeqProd a p) :
    Tendsto (partialProd a) atTop (𝓝 p) :=
  h.2.2

lemma HasSeqProd.seqMultipliable {a : ℕ → ℝ} {p : ℝ} (h : HasSeqProd a p) :
    SeqMultipliable a :=
  ⟨p, h⟩

lemma HasSeqProd.unique {a : ℕ → ℝ} {p₁ p₂ : ℝ} (h₁ : HasSeqProd a p₁) (h₂ : HasSeqProd a p₂) :
    p₁ = p₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

lemma HasSeqProd.seqProd_eq {a : ℕ → ℝ} {p : ℝ} (h : HasSeqProd a p) :
    seqProd a = p := by
  have hm : SeqMultipliable a := h.seqMultipliable
  rw [seqProd_def]
  split_ifs
  exact (Classical.choose_spec hm).unique h

lemma SeqMultipliable.hasSeqProd {a : ℕ → ℝ} (h : SeqMultipliable a) :
    HasSeqProd a (seqProd a) := by
  obtain ⟨p, hp⟩ := h
  rwa [hp.seqProd_eq]

lemma SeqMultipliable.pos_terms {a : ℕ → ℝ} (h : SeqMultipliable a) (n : ℕ) : 0 < a n :=
  h.hasSeqProd.pos_terms n

lemma SeqMultipliable.pos_seqProd {a : ℕ → ℝ} (h : SeqMultipliable a) : 0 < seqProd a :=
  h.hasSeqProd.pos_limit

lemma HasSeqProd.mul {a b : ℕ → ℝ} {p q : ℝ} (ha : HasSeqProd a p) (hb : HasSeqProd b q) :
    HasSeqProd (fun n ↦ a n * b n) (p * q) := by
  refine ⟨fun n ↦ mul_pos (ha.pos_terms n) (hb.pos_terms n), mul_pos ha.pos_limit hb.pos_limit, ?_⟩
  exact (ha.tendsto.mul hb.tendsto).congr fun n ↦ (partialProd_mul a b n).symm

lemma HasSeqProd.inv {a : ℕ → ℝ} {p : ℝ} (ha : HasSeqProd a p) :
    HasSeqProd (fun n ↦ (a n)⁻¹) p⁻¹ := by
  refine ⟨fun n ↦ inv_pos.mpr (ha.pos_terms n), inv_pos.mpr ha.pos_limit, ?_⟩
  exact (ha.tendsto.inv₀ ha.pos_limit.ne').congr fun n ↦ (partialProd_inv a n).symm

lemma HasSeqProd.div {a b : ℕ → ℝ} {p q : ℝ} (ha : HasSeqProd a p) (hb : HasSeqProd b q) :
    HasSeqProd (fun n ↦ a n / b n) (p / q) := by
  simpa only [div_eq_mul_inv] using ha.mul hb.inv

lemma HasSeqProd.rpow {a : ℕ → ℝ} {p : ℝ} (ha : HasSeqProd a p) (r : ℝ) :
    HasSeqProd (fun n ↦ a n ^ r) (p ^ r) := by
  refine ⟨fun n ↦ Real.rpow_pos_of_pos (ha.pos_terms n) r, Real.rpow_pos_of_pos ha.pos_limit r, ?_⟩
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ r) p :=
    Real.continuousAt_rpow_const _ _ (Or.inl ha.pos_limit.ne')
  have hcomp : Tendsto (fun n ↦ (partialProd a n) ^ r) atTop (𝓝 (p ^ r)) :=
    hcont.tendsto.comp ha.tendsto
  exact hcomp.congr fun n ↦ (partialProd_rpow (fun k ↦ (ha.pos_terms k).le) r n).symm

lemma HasSeqProd.le_of_forall_le {a b : ℕ → ℝ} {p q : ℝ} (ha : HasSeqProd a p)
    (hb : HasSeqProd b q) (hle : ∀ n, a n ≤ b n) : p ≤ q := by
  refine le_of_tendsto_of_tendsto ha.tendsto hb.tendsto (Eventually.of_forall fun n ↦ ?_)
  exact finset_prod_le_prod_nonneg _ (fun k _ ↦ (ha.pos_terms k).le) (fun k _ ↦ hle k)

lemma seqMultipliable_of_monotone_bddAbove {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n)
    (hbdd : ∃ M, ∀ n, partialProd a n ≤ M) : SeqMultipliable a := by
  have ha_pos : ∀ n, 0 < a n := fun n ↦ lt_of_lt_of_le zero_lt_one (ha n)
  have hmono : Monotone (partialProd a) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [partialProd_succ]
    exact le_mul_of_one_le_right (partialProd_pos ha_pos n).le (ha (n + 1))
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨⨆ n, partialProd a n, ha_pos, ?_, ?_⟩
  · have ha0 : 0 < partialProd a 0 := partialProd_pos ha_pos 0
    exact lt_of_lt_of_le ha0 (le_ciSup ⟨M, Set.forall_mem_range.mpr hM⟩ 0)
  · exact tendsto_atTop_ciSup hmono ⟨M, Set.forall_mem_range.mpr hM⟩

/-- Necessary condition for sequential convergence of a positive infinite product: `a_n → 1`. -/
lemma HasSeqProd.tendsto_one {a : ℕ → ℝ} {p : ℝ} (h : HasSeqProd a p) :
    Tendsto a atTop (𝓝 1) := by
  have hshift : Tendsto (fun n ↦ partialProd a (n + 1)) atTop (𝓝 p) :=
    h.tendsto.comp (tendsto_add_atTop_nat 1)
  have hdiv : Tendsto (fun n ↦ partialProd a (n + 1) / partialProd a n) atTop (𝓝 (p / p)) :=
    hshift.div h.tendsto h.pos_limit.ne'
  rw [div_self h.pos_limit.ne'] at hdiv
  have heq : (fun n ↦ partialProd a (n + 1) / partialProd a n) = fun n ↦ a (n + 1) := by
    ext n
    rw [partialProd_succ,
      mul_div_cancel_left₀ _ (partialProd_ne_zero (fun k ↦ (h.pos_terms k).ne') n)]
  rw [heq] at hdiv
  exact (tendsto_add_atTop_iff_nat 1).mp hdiv

lemma SeqMultipliable.tendsto_one {a : ℕ → ℝ} (h : SeqMultipliable a) :
    Tendsto a atTop (𝓝 1) :=
  h.hasSeqProd.tendsto_one

/-- Cauchy criterion for positive infinite products (Theorem 1.3): `∏ a_n` converges sequentially
iff for every `ε > 0`, there exists `n₀` such that `|∏_{k=m}^n a_k - 1| < ε` for all
`n₀ ≤ m ≤ n`. -/
theorem hasSeqProd_iff_cauchy {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    SeqMultipliable a ↔ ∀ ε > 0, ∃ n₀, ∀ m n, n₀ ≤ m → m ≤ n →
      |∏ k ∈ Finset.Icc m n, a k - 1| < ε := by
  constructor
  · rintro ⟨p, hp⟩ ε hε
    have hp_pos : 0 < p := hp.pos_limit
    have hlim : Tendsto (fun n ↦ partialProd a n) atTop (𝓝 p) := hp.tendsto
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hlim (p / 2) (half_pos hp_pos)
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hlim (p * ε / 4) (by positivity)
    obtain ⟨n₃, hn₃⟩ := Metric.tendsto_atTop.mp hp.tendsto_one ε hε
    refine ⟨max (max n₁ n₂ + 1) n₃, fun m n hm hmn ↦ ?_⟩
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp only [Finset.Icc_self, Finset.prod_singleton]
      exact hn₃ m (le_trans (le_max_right _ _) hm)
    · have hm_pos : 1 ≤ m := by
        have := le_trans (le_max_left _ _) hm
        omega
      obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hm'_n₁ : n₁ ≤ m' := by
        have := le_trans (le_max_left _ _) hm
        omega
      have hm'_n₂ : n₂ ≤ m' := by
        have := le_trans (le_max_left _ _) hm
        omega
      have hm'_lt_n : m' < n := by omega
      have hn_n₂ : n₂ ≤ n := le_trans hm'_n₂ hm'_lt_n.le
      have hpm'_half : p / 2 < partialProd a m' := by
        have hdist := hn₁ m' hm'_n₁
        rw [Real.dist_eq, abs_lt] at hdist
        linarith
      have hdist_m' : |partialProd a m' - p| < p * ε / 4 := hn₂ m' hm'_n₂
      have hdist_n : |partialProd a n - p| < p * ε / 4 := hn₂ n hn_n₂
      have hsub : |partialProd a n - partialProd a m'| < p * ε / 2 := by
        calc |partialProd a n - partialProd a m'|
            = |(partialProd a n - p) - (partialProd a m' - p)| := by ring_nf
          _ ≤ |partialProd a n - p| + |partialProd a m' - p| := abs_sub _ _
          _ < p * ε / 4 + p * ε / 4 := add_lt_add hdist_n hdist_m'
          _ = p * ε / 2 := by ring
      have hdiv_prod : partialProd a n / partialProd a m' = ∏ k ∈ Finset.Icc m n, a k := by
        rw [hm_eq]
        exact partialProd_div_partialProd (fun k ↦ (ha k).ne') hm'_lt_n
      rw [← hdiv_prod]
      have hdiv_eq : partialProd a n / partialProd a m' - 1 =
          (partialProd a n - partialProd a m') / partialProd a m' := by
        rw [sub_div, div_self (partialProd_ne_zero (fun k ↦ (ha k).ne') m')]
      rw [hdiv_eq, abs_div, abs_of_pos (partialProd_pos ha m'),
        div_lt_iff₀ (partialProd_pos ha m')]
      calc |partialProd a n - partialProd a m'| < p * ε / 2 := hsub
        _ = ε * (p / 2) := by ring
        _ < ε * partialProd a m' := mul_lt_mul_of_pos_left hpm'_half hε
  · intro hcauchy
    obtain ⟨n₁, hn₁⟩ := hcauchy (1 / 2) (by norm_num)
    have hlow : ∀ k, n₁ ≤ k → (1 / 2 : ℝ) * partialProd a n₁ ≤ partialProd a k := by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · linarith [partialProd_pos ha n₁]
      · have h1 := hn₁ (n₁ + 1) k (Nat.le_succ n₁) (Nat.succ_le_of_lt hlt)
        rw [← @partialProd_div_partialProd a (fun j ↦ (ha j).ne') n₁ k hlt, abs_lt] at h1
        have hpos := partialProd_pos ha n₁
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos] at h1
        linarith
    have hupp : ∀ k, n₁ ≤ k → partialProd a k ≤ (3 / 2 : ℝ) * partialProd a n₁ := by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · linarith [partialProd_pos ha n₁]
      · have h1 := hn₁ (n₁ + 1) k (Nat.le_succ n₁) (Nat.succ_le_of_lt hlt)
        rw [← @partialProd_div_partialProd a (fun j ↦ (ha j).ne') n₁ k hlt, abs_lt] at h1
        have hpos := partialProd_pos ha n₁
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos] at h1
        linarith
    have hcauchy_seq : CauchySeq (partialProd a) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hM_pos : 0 < (3 / 2 : ℝ) * partialProd a n₁ := by
        have := partialProd_pos ha n₁
        positivity
      obtain ⟨n₂, hn₂⟩ := hcauchy (ε / ((3 / 2 : ℝ) * partialProd a n₁)) (div_pos hε hM_pos)
      refine ⟨max n₁ n₂, fun m hm n hn ↦ ?_⟩
      suffices hle_case : ∀ p q, max n₁ n₂ ≤ p → p ≤ q →
          dist (partialProd a p) (partialProd a q) < ε by
        rcases le_total m n with hmn | hnm
        · exact hle_case m n hm hmn
        · rw [dist_comm]
          exact hle_case n m hn hnm
      intro p q hp hpq
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · simp [hε]
      · rw [Real.dist_eq]
        have hprod_eq : partialProd a p - partialProd a q =
            partialProd a p * (1 - ∏ k ∈ Finset.Icc (p + 1) q, a k) := by
          rw [← @partialProd_div_partialProd a (fun j ↦ (ha j).ne') p q hlt]
          field_simp [partialProd_ne_zero (fun j ↦ (ha j).ne') p]
        rw [hprod_eq, abs_mul, abs_of_pos (partialProd_pos ha p), abs_sub_comm]
        have h1 := hn₂ (p + 1) q (le_trans (le_max_right _ _) (Nat.le_succ_of_le hp))
          (Nat.succ_le_of_lt hlt)
        have h2 := hupp p (le_trans (le_max_left _ _) hp)
        calc partialProd a p * |∏ k ∈ Finset.Icc (p + 1) q, a k - 1|
            ≤ ((3 / 2 : ℝ) * partialProd a n₁) * |∏ k ∈ Finset.Icc (p + 1) q, a k - 1| :=
              mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
          _ < ((3 / 2 : ℝ) * partialProd a n₁) * (ε / ((3 / 2 : ℝ) * partialProd a n₁)) :=
              mul_lt_mul_of_pos_left h1 hM_pos
          _ = ε := mul_div_cancel₀ _ hM_pos.ne'
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy_seq
    have hp_ge : (1 / 2 : ℝ) * partialProd a n₁ ≤ p :=
      ge_of_tendsto hp (Filter.eventually_atTop.mpr ⟨n₁, hlow⟩)
    have hp_pos : 0 < p := by
      have := partialProd_pos ha n₁
      linarith
    exact ⟨p, ha, hp_pos, hp⟩

/-- Strict-index variant of the Cauchy criterion (Theorem 1.3 with `n > m ≥ n₀`). -/
theorem hasSeqProd_iff_cauchy_lt {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    SeqMultipliable a ↔ ∀ ε > 0, ∃ n₀, ∀ m n, n₀ ≤ m → m < n →
      |∏ k ∈ Finset.Icc m n, a k - 1| < ε := by
  rw [hasSeqProd_iff_cauchy ha]
  refine ⟨fun h ε hε ↦ let ⟨n₀, hn₀⟩ := h ε hε; ⟨n₀, fun m n hm hmn ↦ hn₀ m n hm hmn.le⟩, ?_⟩
  intro h ε hε
  obtain ⟨n₀, hn₀⟩ := h (min (1 / 2) (ε / 4)) (by positivity)
  refine ⟨n₀, fun m n hm hmn ↦ ?_⟩
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp only [Finset.Icc_self, Finset.prod_singleton]
    have h1 := hn₀ m (m + 2) hm (by omega)
    have h2 := hn₀ (m + 1) (m + 2) (Nat.le_succ_of_le hm) (Nat.lt_succ_self (m + 1))
    have hid2 : ∏ k ∈ Finset.Icc (m + 1) (m + 2), a k = a (m + 1) * a (m + 2) := by
      have : Finset.Icc (m + 1) (m + 2) = {m + 1, m + 2} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [this, Finset.prod_pair (Nat.ne_of_lt (Nat.lt_succ_self (m + 1)))]
    have hid1 : ∏ k ∈ Finset.Icc m (m + 2), a k = a m * (a (m + 1) * a (m + 2)) := by
      have hsub : Finset.Icc m (m + 2) = insert m (Finset.Icc (m + 1) (m + 2)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Icc (m + 1) (m + 2) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsub, Finset.prod_insert hnotmem, hid2]
    rw [hid1, abs_lt] at h1
    rw [hid2, abs_lt] at h2
    have hmin1 : min (1 / 2) (ε / 4) ≤ 1 / 2 := min_le_left _ _
    have hmin2 : min (1 / 2) (ε / 4) ≤ ε / 4 := min_le_right _ _
    have hden_gt : (1 / 2 : ℝ) < a (m + 1) * a (m + 2) := by linarith
    have hnum_lt : a m * (a (m + 1) * a (m + 2)) < 1 + ε / 4 := by linarith
    have hnum_gt : 1 - ε / 4 < a m * (a (m + 1) * a (m + 2)) := by linarith
    have hden_lt : a (m + 1) * a (m + 2) < 1 + ε / 4 := by linarith
    have ham_eq : a m - 1 =
        (a m * (a (m + 1) * a (m + 2)) - a (m + 1) * a (m + 2)) / (a (m + 1) * a (m + 2)) := by
      have hne : a (m + 1) * a (m + 2) ≠ 0 := mul_ne_zero (ha (m + 1)).ne' (ha (m + 2)).ne'
      rw [eq_div_iff hne]
      ring
    rw [ham_eq, abs_div, abs_of_pos (mul_pos (ha (m + 1)) (ha (m + 2))),
      div_lt_iff₀ (mul_pos (ha (m + 1)) (ha (m + 2)))]
    have habs : |a m * (a (m + 1) * a (m + 2)) - a (m + 1) * a (m + 2)| < ε / 2 := by
      rw [abs_lt]; constructor <;> linarith
    nlinarith
  · exact lt_of_lt_of_le (hn₀ m n hm hlt) (le_trans (min_le_right _ _) (by linarith))

/-- Remark 1.4 (block decomposition): if a strictly increasing sequence `p : ℕ → ℕ` partitions `ℕ`
into blocks `(-∞, p 0]`, `(p 0, p 1]`, `(p 1, p 2]`, ..., and both the odd-block subproduct and
the even-block subproduct converge to positive limits `r` and `s`, then `∏ a_n` converges to
`r * s`. -/
lemma hasSeqProd_of_block_subproducts {a : ℕ → ℝ} {p : ℕ → ℕ}
    (hp : StrictMono p) {r s : ℝ}
    (hodd : HasSeqProd (fun k ↦ by
      classical
      exact if k ≤ p 0 ∨ ∃ j, p (2 * j + 1) < k ∧ k ≤ p (2 * j + 2) then a k else 1) r)
    (heven : HasSeqProd (fun k ↦ by
      classical
      exact if ∃ j, p (2 * j) < k ∧ k ≤ p (2 * j + 1) then a k else 1) s) :
    HasSeqProd a (r * s) := by
  classical
  have heq : a = fun k ↦
      (if k ≤ p 0 ∨ ∃ j, p (2 * j + 1) < k ∧ k ≤ p (2 * j + 2) then a k else 1) *
      (if ∃ j, p (2 * j) < k ∧ k ≤ p (2 * j + 1) then a k else 1) := by
    ext k
    by_cases hk0 : k ≤ p 0
    · have hnot : ¬ ∃ j, p (2 * j) < k ∧ k ≤ p (2 * j + 1) := by
        rintro ⟨j, hj1, _⟩
        have : p 0 ≤ p (2 * j) := hp.monotone (Nat.zero_le _)
        omega
      simp only [hk0, true_or, ↓reduceIte, hnot, mul_one]
    · have hgt : p 0 < k := Nat.lt_of_not_ge hk0
      have hex : ∃ m, p m < k ∧ k ≤ p (m + 1) := by
        have ht : ∃ m, k ≤ p m := ⟨k, hp.id_le k⟩
        have hm₁ : k ≤ p (Nat.find ht) := Nat.find_spec ht
        have hm₁_ne : Nat.find ht ≠ 0 := fun h0 ↦ by rw [h0] at hm₁; omega
        obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₁_ne
        have hm_lt : p m < k := Nat.lt_of_not_ge (Nat.find_min ht (by omega))
        refine ⟨m, hm_lt, ?_⟩
        have hm_succ : Nat.find ht = m + 1 := hm_eq
        rwa [hm_succ] at hm₁
      obtain ⟨m, hm1, hm2⟩ := hex
      rcases Nat.even_or_odd m with ⟨j, hm_even⟩ | ⟨j, hm_odd⟩
      · have hm1' : p (2 * j) < k := by convert hm1 using 2; omega
        have hm2' : k ≤ p (2 * j + 1) := by convert hm2 using 2; omega
        have hnot_odd : ¬ (k ≤ p 0 ∨ ∃ i, p (2 * i + 1) < k ∧ k ≤ p (2 * i + 2)) := by
          rintro (hkle | ⟨i, hi1, hi2⟩)
          · omega
          · by_cases hij : i < j
            · have : p (2 * i + 2) ≤ p (2 * j) := hp.monotone (by omega)
              omega
            · have : p (2 * j + 1) ≤ p (2 * i + 1) := hp.monotone (by omega)
              omega
        have hev : ∃ i, p (2 * i) < k ∧ k ≤ p (2 * i + 1) := ⟨j, hm1', hm2'⟩
        simp only [hnot_odd, ↓reduceIte, hev, one_mul]
      · have hm1' : p (2 * j + 1) < k := by convert hm1 using 2; omega
        have hm2' : k ≤ p (2 * j + 2) := by convert hm2 using 2; omega
        have hodd_cond : k ≤ p 0 ∨ ∃ i, p (2 * i + 1) < k ∧ k ≤ p (2 * i + 2) :=
          Or.inr ⟨j, hm1', hm2'⟩
        have hnot_ev : ¬ ∃ i, p (2 * i) < k ∧ k ≤ p (2 * i + 1) := by
          rintro ⟨i, hi1, hi2⟩
          by_cases hij : i ≤ j
          · have : p (2 * i + 1) ≤ p (2 * j + 1) := hp.monotone (by omega)
            omega
          · have : p (2 * j + 2) ≤ p (2 * i) := hp.monotone (by omega)
            omega
        simp only [hodd_cond, ↓reduceIte, hnot_ev, mul_one]
  rw [heq]
  convert hodd.mul heven using 2

/-- Remark 1.4 (interleaving): if `∏ b_n` converges to `r` and `∏ c_n` converges to `s`, then the
interleaved product `b_0 c_0 b_1 c_1 ...` converges to `r * s`. -/
lemma hasSeqProd_interleave_mul {b c : ℕ → ℝ} {r s : ℝ}
    (hb : HasSeqProd b r) (hc : HasSeqProd c s) :
    HasSeqProd (fun n ↦ if Even n then b (n / 2) else c (n / 2)) (r * s) := by
  let d : ℕ → ℝ := fun n ↦ if Even n then b (n / 2) else c (n / 2)
  have hd_pos : ∀ n, 0 < d n := fun n ↦ by
    dsimp [d]
    split_ifs
    · exact hb.pos_terms _
    · exact hc.pos_terms _
  have heven_prod : ∀ k, partialProd d (2 * k + 1) = partialProd b k * partialProd c k := by
    intro k
    induction k with
    | zero =>
      simp [d, partialProd_succ]
    | succ k ih =>
      have h1 : partialProd d (2 * (k + 1) + 1) =
          partialProd d (2 * k + 1) * d (2 * k + 2) * d (2 * k + 3) := by
        have : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
        rw [this, partialProd_succ, partialProd_succ]
      have hd_even : d (2 * k + 2) = b (k + 1) := by
        have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
        have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
        simp [d, hev, hdiv]
      have hd_odd : d (2 * k + 3) = c (k + 1) := by
        have hodd : ¬ Even (2 * k + 3) := by
          rintro ⟨m, hm⟩; omega
        have hdiv : (2 * k + 3) / 2 = k + 1 := by omega
        simp [d, hodd, hdiv]
      rw [h1, ih, hd_even, hd_odd, partialProd_succ, partialProd_succ]
      ring
  have hodd_tendsto : Tendsto (fun k ↦ partialProd d (2 * k + 1)) atTop (𝓝 (r * s)) := by
    simp_rw [heven_prod]
    exact hb.tendsto.mul hc.tendsto
  have heven_tendsto : Tendsto (fun k ↦ partialProd d (2 * k)) atTop (𝓝 (r * s)) := by
    have hrel : (fun k ↦ partialProd d (2 * k)) =
        fun k ↦ partialProd d (2 * k + 1) / c k := by
      ext k
      have hodd : ¬ Even (2 * k + 1) := by
        rintro ⟨m, hm⟩; omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have hstep : partialProd d (2 * k + 1) = partialProd d (2 * k) * c k := by
        rw [partialProd_succ]
        simp [d, hodd, hdiv]
      rw [hstep, mul_div_cancel_right₀ _ (hc.pos_terms k).ne']
    rw [hrel]
    have hlim : Tendsto (fun k ↦ partialProd d (2 * k + 1) / c k) atTop (𝓝 (r * s / 1)) :=
      hodd_tendsto.div hc.tendsto_one one_ne_zero
    rwa [div_one] at hlim
  refine ⟨hd_pos, mul_pos hb.pos_limit hc.pos_limit, ?_⟩
  rw [Metric.tendsto_atTop] at heven_tendsto hodd_tendsto ⊢
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := heven_tendsto ε hε
  obtain ⟨k₂, hk₂⟩ := hodd_tendsto ε hε
  refine ⟨2 * max k₁ k₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k₁ ≤ k := by
      have := le_max_left k₁ k₂; omega
    simpa [two_mul] using hk₁ k hk
  · have hk : k₂ ≤ k := by
      have := le_max_right k₁ k₂; omega
    exact hk₂ k hk

/-- Remark 1.4 (alternating quotient interleaving): if `∏ b_n` converges to `r` and `∏ c_n`
converges to `s`, then `b_0 c_0⁻¹ b_1 c_1⁻¹ ...` converges to `r * s⁻¹`. -/
lemma hasSeqProd_interleave_div {b c : ℕ → ℝ} {r s : ℝ}
    (hb : HasSeqProd b r) (hc : HasSeqProd c s) :
    HasSeqProd (fun n ↦ if Even n then b (n / 2) else (c (n / 2))⁻¹) (r * s⁻¹) :=
  hasSeqProd_interleave_mul hb hc.inv

/-! ### Section 2: Modulus Function for Multiplication and `m`-Absolute Convergence -/

/-- The multiplicative modulus function `|x|_× = max x x⁻¹` (Definition 2.1). -/
@[expose] noncomputable def mulModulus (x : ℝ) : ℝ :=
  max x x⁻¹

lemma mulModulus_def (x : ℝ) : mulModulus x = max x x⁻¹ :=
  rfl

@[simp]
lemma mulModulus_one : mulModulus 1 = 1 := by
  simp [mulModulus]

lemma mulModulus_eq_of_one_le {x : ℝ} (hx : 1 ≤ x) : mulModulus x = x := by
  have hinv : x⁻¹ ≤ x := le_trans (inv_le_one_of_one_le₀ hx) hx
  exact max_eq_left hinv

lemma mulModulus_eq_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : mulModulus x = x⁻¹ := by
  have hinv : x ≤ x⁻¹ := le_trans hx1 ((one_le_inv₀ hx0).mpr hx1)
  exact max_eq_right hinv

lemma one_le_mulModulus {x : ℝ} (hx : 0 < x) : 1 ≤ mulModulus x := by
  rcases le_total 1 x with hx1 | hx1
  · rwa [mulModulus_eq_of_one_le hx1]
  · rw [mulModulus_eq_of_le_one hx hx1]
    exact (one_le_inv₀ hx).mpr hx1

lemma mulModulus_pos {x : ℝ} (hx : 0 < x) : 0 < mulModulus x :=
  lt_of_lt_of_le zero_lt_one (one_le_mulModulus hx)

lemma inv_mulModulus_le {x : ℝ} (hx : 0 < x) : (mulModulus x)⁻¹ ≤ x := by
  rcases le_total 1 x with hx1 | hx1
  · rw [mulModulus_eq_of_one_le hx1]
    exact le_trans (inv_le_one_of_one_le₀ hx1) hx1
  · rw [mulModulus_eq_of_le_one hx hx1, inv_inv]

lemma le_mulModulus (x : ℝ) : x ≤ mulModulus x :=
  le_max_left x x⁻¹

lemma inv_le_mulModulus (x : ℝ) : x⁻¹ ≤ mulModulus x :=
  le_max_right x x⁻¹

@[simp]
lemma mulModulus_inv (x : ℝ) : mulModulus x⁻¹ = mulModulus x := by
  simp [mulModulus, max_comm]

@[simp]
lemma mulModulus_eq_one_iff {x : ℝ} (hx : 0 < x) : mulModulus x = 1 ↔ x = 1 := by
  constructor
  · intro h
    have h1 : x ≤ 1 := by
      have := le_mulModulus x; linarith
    have h2 : 1 ≤ x := by
      have := inv_mulModulus_le hx; rw [h, inv_one] at this; exact this
    linarith
  · rintro rfl
    exact mulModulus_one

lemma mulModulus_lt_iff {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    mulModulus x < c ↔ c⁻¹ < x ∧ x < c := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  rw [mulModulus_def, max_lt_iff, inv_lt_comm₀ hx hc0]
  exact and_comm

lemma mulModulus_le_iff {x c : ℝ} (hx : 0 < x) (hc : 1 ≤ c) :
    mulModulus x ≤ c ↔ c⁻¹ ≤ x ∧ x ≤ c := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  rw [mulModulus_def, max_le_iff, inv_le_comm₀ hx hc0]
  exact and_comm

/-- Submultiplicativity of the multiplicative modulus (Definition 2.1):
`|x * y|_× ≤ |x|_× * |y|_×` for `x > 0` and `y > 0`. -/
lemma mulModulus_mul_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mulModulus (x * y) ≤ mulModulus x * mulModulus y := by
  rw [mulModulus_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · exact mul_le_mul (le_mulModulus x) (le_mulModulus y) hy.le (mulModulus_pos hx).le
  · rw [mul_inv, mul_comm]
    calc y⁻¹ * x⁻¹ ≤ mulModulus y * mulModulus x :=
          mul_le_mul (inv_le_mulModulus y) (inv_le_mulModulus x)
            (inv_nonneg.mpr hx.le) (mulModulus_pos hy).le
      _ = mulModulus x * mulModulus y := mul_comm _ _

/-- Power identity for the multiplicative modulus: `|x ^ r|_× = |x|_× ^ |r|` for `x > 0`. -/
lemma mulModulus_rpow {x : ℝ} (hx : 0 < x) (r : ℝ) :
    mulModulus (x ^ r) = mulModulus x ^ |r| := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    rcases le_total 1 x with hx1 | hx1
    · rw [mulModulus_eq_of_one_le hx1,
        mulModulus_eq_of_one_le (Real.one_le_rpow hx1 hr)]
    · rw [mulModulus_eq_of_le_one hx hx1,
        mulModulus_eq_of_le_one (Real.rpow_pos_of_pos hx r) (Real.rpow_le_one hx.le hx1 hr),
        Real.inv_rpow hx.le]
  · rw [abs_of_nonpos hr]
    have hneg : 0 ≤ -r := neg_nonneg.mpr hr
    have hinv_eq : x ^ r = (x⁻¹) ^ (-r) := by
      rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg]
    rw [hinv_eq, ← mulModulus_inv x]
    rcases le_total 1 x⁻¹ with hx1 | hx1
    · rw [mulModulus_eq_of_one_le hx1,
        mulModulus_eq_of_one_le (Real.one_le_rpow hx1 hneg)]
    · rw [mulModulus_eq_of_le_one (inv_pos.mpr hx) hx1,
        mulModulus_eq_of_le_one (Real.rpow_pos_of_pos (inv_pos.mpr hx) (-r))
          (Real.rpow_le_one (inv_nonneg.mpr hx.le) hx1 hneg),
        Real.inv_rpow (inv_nonneg.mpr hx.le)]

lemma mulModulus_rpow_le {x : ℝ} (hx : 0 < x) {r M : ℝ} (hr : |r| ≤ M) :
    mulModulus (x ^ r) ≤ mulModulus x ^ M := by
  rw [mulModulus_rpow hx r]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_mulModulus hx) hr

/-- Finite-product submultiplicativity of `mulModulus`. -/
lemma mulModulus_prod_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    mulModulus (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mulModulus (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 0 < f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact le_trans (mulModulus_mul_le ha_pos (Finset.prod_pos hs_pos))
      (mul_le_mul_of_nonneg_left (ih hs_pos) (mulModulus_pos ha_pos).le)

lemma inv_prod_mulModulus_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, mulModulus (f i))⁻¹ ≤ ∏ i ∈ s, f i := by
  have hpos : 0 < ∏ i ∈ s, f i := Finset.prod_pos hf
  exact le_trans (inv_anti₀ (mulModulus_pos hpos) (mulModulus_prod_le s hf))
    (inv_mulModulus_le hpos)

lemma prod_le_prod_mulModulus {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, mulModulus (f i) :=
  le_trans (le_mulModulus _) (mulModulus_prod_le s hf)

lemma tendsto_mulModulus_one_iff {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    Tendsto (fun n ↦ mulModulus (a n)) atTop (𝓝 1) ↔ Tendsto a atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    have hd_pos : 0 < min (1 / 2 : ℝ) (ε / 2) := lt_min (by norm_num) (half_pos hε)
    obtain ⟨N, hN⟩ := h (min (1 / 2) (ε / 2)) hd_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (one_le_mulModulus (ha n)))] at h1
    have hlt : mulModulus (a n) < 1 + min (1 / 2) (ε / 2) := by linarith
    have hlt1 : 1 < 1 + min (1 / 2) (ε / 2) := by linarith
    obtain ⟨hlow, hupp⟩ := (mulModulus_lt_iff (ha n) hlt1).mp hlt
    have hm1 : min (1 / 2) (ε / 2) ≤ 1 / 2 := min_le_left _ _
    have hm2 : min (1 / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_lt]
    constructor
    · have hinv_gt : 1 - ε < (1 + min (1 / 2) (ε / 2))⁻¹ := by
        rw [← one_div, lt_div_iff₀ (by linarith)]
        nlinarith
      linarith
    · linarith
  · intro h ε hε
    have hd_pos : 0 < min (1 / 2 : ℝ) (ε / 2) := lt_min (by norm_num) (half_pos hε)
    obtain ⟨N, hN⟩ := h (min (1 / 2) (ε / 2)) hd_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, abs_lt] at h1
    have hm1 : min (1 / 2) (ε / 2) ≤ 1 / 2 := min_le_left _ _
    have hm2 : min (1 / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (one_le_mulModulus (ha n)))]
    have hbound : mulModulus (a n) < 1 + ε := by
      rw [mulModulus_lt_iff (ha n) (by linarith)]
      constructor
      · rw [← one_div, div_lt_iff₀ (by linarith)]
        nlinarith
      · linarith
    linarith

/-- Multiplicative positive part `p = (|x|_× * x)^{1/2}` of `x > 0` (Lemma 2.2). -/
@[expose] noncomputable def mulPosPart (x : ℝ) : ℝ :=
  (mulModulus x * x) ^ ((1 : ℝ) / 2)

/-- Multiplicative negative part `q = (|x|_× / x)^{1/2}` of `x > 0` (Lemma 2.2). -/
@[expose] noncomputable def mulNegPart (x : ℝ) : ℝ :=
  (mulModulus x / x) ^ ((1 : ℝ) / 2)

lemma mulPosPart_def (x : ℝ) : mulPosPart x = (mulModulus x * x) ^ ((1 : ℝ) / 2) :=
  rfl

lemma mulNegPart_def (x : ℝ) : mulNegPart x = (mulModulus x / x) ^ ((1 : ℝ) / 2) :=
  rfl

lemma mulPosPart_pos {x : ℝ} (hx : 0 < x) : 0 < mulPosPart x :=
  Real.rpow_pos_of_pos (mul_pos (mulModulus_pos hx) hx) _

lemma mulNegPart_pos {x : ℝ} (hx : 0 < x) : 0 < mulNegPart x :=
  Real.rpow_pos_of_pos (div_pos (mulModulus_pos hx) hx) _

/-- Lemma 2.2: `p / q = x` for `x > 0`. -/
lemma mulPosPart_div_mulNegPart {x : ℝ} (hx : 0 < x) :
    mulPosPart x / mulNegPart x = x := by
  have hm_pos : 0 < mulModulus x := mulModulus_pos hx
  rw [mulPosPart_def, mulNegPart_def,
    ← Real.div_rpow (mul_nonneg hm_pos.le hx.le) (div_nonneg hm_pos.le hx.le)]
  have hdiv : (mulModulus x * x) / (mulModulus x / x) = x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    field_simp [hm_pos.ne', hx.ne']
  rw [hdiv, ← Real.rpow_mul hx.le]
  norm_num

/-- Lemma 2.2: `p * q = |x|_×` for `x > 0`. -/
lemma mulPosPart_mul_mulNegPart {x : ℝ} (hx : 0 < x) :
    mulPosPart x * mulNegPart x = mulModulus x := by
  have hm_pos : 0 < mulModulus x := mulModulus_pos hx
  rw [mulPosPart_def, mulNegPart_def,
    ← Real.mul_rpow (mul_nonneg hm_pos.le hx.le) (div_nonneg hm_pos.le hx.le)]
  have hmul : (mulModulus x * x) * (mulModulus x / x) = (mulModulus x) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    field_simp [hx.ne']
  rw [hmul, ← Real.rpow_mul hm_pos.le]
  norm_num

/-- Lemma 2.2: `p ≥ 1` for `x > 0`. -/
lemma one_le_mulPosPart {x : ℝ} (hx : 0 < x) : 1 ≤ mulPosPart x := by
  rw [mulPosPart_def]
  refine Real.one_le_rpow ?_ (by norm_num)
  have hinv := inv_mulModulus_le hx
  rw [inv_le_comm₀ (mulModulus_pos hx) hx] at hinv
  calc (1 : ℝ) = x * x⁻¹ := (mul_inv_cancel₀ hx.ne').symm
    _ ≤ x * mulModulus x := mul_le_mul_of_nonneg_left hinv hx.le
    _ = mulModulus x * x := mul_comm _ _

/-- Lemma 2.2: `q ≥ 1` for `x > 0`. -/
lemma one_le_mulNegPart {x : ℝ} (hx : 0 < x) : 1 ≤ mulNegPart x := by
  rw [mulNegPart_def]
  refine Real.one_le_rpow ?_ (by norm_num)
  rw [one_le_div hx]
  exact le_mulModulus x

/-- An infinite product `∏_{n=0}^∞ a_n` of positive reals converges `m`-absolutely if
`∏_{n=0}^∞ |a_n|_×` converges sequentially (Definition 2.3). -/
@[expose] def MAbsMultipliable (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 < a n) ∧ SeqMultipliable (fun n ↦ mulModulus (a n))

@[simp]
lemma mAbsMultipliable_iff (a : ℕ → ℝ) :
    MAbsMultipliable a ↔ (∀ n, 0 < a n) ∧ SeqMultipliable (fun n ↦ mulModulus (a n)) :=
  Iff.rfl

lemma MAbsMultipliable.pos_terms {a : ℕ → ℝ} (h : MAbsMultipliable a) (n : ℕ) : 0 < a n :=
  h.1 n

lemma MAbsMultipliable.seqMultipliable_mulModulus {a : ℕ → ℝ} (h : MAbsMultipliable a) :
    SeqMultipliable (fun n ↦ mulModulus (a n)) :=
  h.2

/-- Lemma 2.4 (convergence): every `m`-absolutely convergent infinite product converges
sequentially. -/
theorem MAbsMultipliable.seqMultipliable {a : ℕ → ℝ} (h : MAbsMultipliable a) :
    SeqMultipliable a := by
  rw [hasSeqProd_iff_cauchy h.pos_terms]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := (hasSeqProd_iff_cauchy
    (fun n ↦ mulModulus_pos (h.pos_terms n))).mp h.seqMultipliable_mulModulus ε hε
  refine ⟨n₀, fun m n hm hmn ↦ ?_⟩
  have h1 := hn₀ m n hm hmn
  have hge : 1 ≤ ∏ k ∈ Finset.Icc m n, mulModulus (a k) :=
    finset_one_le_prod _ fun k _ ↦ one_le_mulModulus (h.pos_terms k)
  rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h1
  have hpos_m : 0 < ∏ k ∈ Finset.Icc m n, mulModulus (a k) :=
    Finset.prod_pos fun k _ ↦ mulModulus_pos (h.pos_terms k)
  have hupp : ∏ k ∈ Finset.Icc m n, a k ≤ ∏ k ∈ Finset.Icc m n, mulModulus (a k) :=
    prod_le_prod_mulModulus _ fun k _ ↦ h.pos_terms k
  have hlow : (∏ k ∈ Finset.Icc m n, mulModulus (a k))⁻¹ ≤ ∏ k ∈ Finset.Icc m n, a k :=
    inv_prod_mulModulus_le _ fun k _ ↦ h.pos_terms k
  rw [abs_lt]
  refine ⟨?_, by linarith⟩
  have hinv_gt : 1 - ε < (∏ k ∈ Finset.Icc m n, mulModulus (a k))⁻¹ := by
    rw [← one_div, lt_div_iff₀ hpos_m]
    nlinarith
  linarith

/-- Lemma 2.4 (comparison bounds):
`(∏_{n=0}^∞ |a_n|_×)⁻¹ ≤ ∏_{n=0}^∞ a_n ≤ ∏_{n=0}^∞ |a_n|_×`. -/
theorem MAbsMultipliable.inv_seqProd_le_and_le_seqProd {a : ℕ → ℝ} (h : MAbsMultipliable a) :
    (seqProd (fun n ↦ mulModulus (a n)))⁻¹ ≤ seqProd a ∧
      seqProd a ≤ seqProd (fun n ↦ mulModulus (a n)) := by
  have hm := h.seqMultipliable_mulModulus.hasSeqProd
  have ha := h.seqMultipliable.hasSeqProd
  refine ⟨?_, ?_⟩
  · have hinv := hm.inv
    exact hinv.le_of_forall_le ha fun n ↦ inv_mulModulus_le (h.pos_terms n)
  · exact ha.le_of_forall_le hm fun n ↦ le_mulModulus (a n)

private lemma tendsto_weighted_geom_mean_one {a t : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hlim : Tendsto a atTop (𝓝 1)) (ht : ∀ n, 0 < t n)
    (hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), t k) atTop atTop) :
    Tendsto (fun n ↦ (∏ k ∈ Finset.range (n + 1), a k ^ t k) ^
      (1 / ∑ k ∈ Finset.range (n + 1), t k)) atTop (𝓝 1) := by
  let T : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), t k
  have hT_pos : ∀ n, 0 < T n := fun n ↦
    Finset.sum_pos (fun k _ ↦ ht k) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  let g : ℕ → ℝ := fun n ↦ (∏ k ∈ Finset.range (n + 1), a k ^ t k) ^ (1 / T n)
  have hg_pos : ∀ n, 0 < g n := fun n ↦
    Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (ha k) (t k)) _
  have hm_lim : Tendsto (fun n ↦ mulModulus (a n)) atTop (𝓝 1) :=
    (tendsto_mulModulus_one_iff ha).mpr hlim
  rw [← tendsto_mulModulus_one_iff hg_pos, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hm_lim (ε / 2) (half_pos hε)
  let M : ℝ := max (1 + ε / 2)
    (Finset.sup' (Finset.range (k₀ + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k₀)⟩ (fun i ↦ mulModulus (a i)))
  have hM_ge : 1 ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hM_bound : ∀ i, mulModulus (a i) ≤ M := by
    intro i
    by_cases hi : i ≤ k₀
    · exact le_trans (Finset.le_sup' (fun j ↦ mulModulus (a j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (le_max_right _ _)
    · push Not at hi
      have h1 := hk₀ i hi.le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (one_le_mulModulus (ha i)))] at h1
      exact le_trans (by linarith) (le_max_left _ _)
  let C : ℝ := ∑ i ∈ Finset.range k₀, t i
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ (ht i).le
  have hexp_tendsto : Tendsto (fun n ↦ M ^ (C / T n)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n ↦ C / T n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsum
    have hcont : Continuous (fun y : ℝ ↦ M ^ y) :=
      Real.continuous_const_rpow (by linarith : M ≠ 0)
    have hcomp : Tendsto (fun n ↦ M ^ (C / T n)) atTop (𝓝 (M ^ (0 : ℝ))) :=
      (hcont.tendsto 0).comp hdiv
    simpa only [Real.rpow_zero] using hcomp
  have hdelta_pos : 0 < ε / (2 * (1 + ε / 2)) := by positivity
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hexp_tendsto (ε / (2 * (1 + ε / 2))) hdelta_pos
  refine ⟨max k₀ n₁, fun n hn ↦ ?_⟩
  have hnk₀ : k₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnn₁ : n₁ ≤ n := le_trans (le_max_right _ _) hn
  have hm_g : mulModulus (g n) ≤
      (∏ i ∈ Finset.range (n + 1), mulModulus (a i) ^ t i) ^ (1 / T n) := by
    dsimp [g]
    have hbase_pos : 0 < ∏ i ∈ Finset.range (n + 1), a i ^ t i :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ha i) (t i)
    rw [mulModulus_rpow hbase_pos, abs_of_pos (one_div_pos.mpr (hT_pos n))]
    refine Real.rpow_le_rpow (mulModulus_pos hbase_pos).le ?_ (one_div_nonneg.mpr (hT_pos n).le)
    calc mulModulus (∏ i ∈ Finset.range (n + 1), a i ^ t i)
        ≤ ∏ i ∈ Finset.range (n + 1), mulModulus (a i ^ t i) :=
          mulModulus_prod_le _ fun i _ ↦ Real.rpow_pos_of_pos (ha i) (t i)
      _ = ∏ i ∈ Finset.range (n + 1), mulModulus (a i) ^ t i := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [mulModulus_rpow (ha i), abs_of_pos (ht i)]
  have hsplit : Finset.range (n + 1) = Finset.range k₀ ∪ Finset.Ico k₀ (n + 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k₀) (Finset.Ico k₀ (n + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
    omega
  have hprod_bound : ∏ i ∈ Finset.range (n + 1), mulModulus (a i) ^ t i ≤
      M ^ C * (1 + ε / 2) ^ (T n - C) := by
    rw [hsplit, Finset.prod_union hdisj]
    have hhead : ∏ i ∈ Finset.range k₀, mulModulus (a i) ^ t i ≤ M ^ C := by
      calc ∏ i ∈ Finset.range k₀, mulModulus (a i) ^ t i
          ≤ ∏ i ∈ Finset.range k₀, M ^ t i :=
            finset_prod_le_prod_nonneg _
              (fun i _ ↦ Real.rpow_nonneg (mulModulus_pos (ha i)).le _)
              (fun i _ ↦ Real.rpow_le_rpow (mulModulus_pos (ha i)).le (hM_bound i) (ht i).le)
        _ = M ^ C := by
            rw [← Real.rpow_sum_of_pos (by linarith : 0 < M)]
    have htail_sum : ∑ i ∈ Finset.Ico k₀ (n + 1), t i = T n - C := by
      have hsum_split : T n = C + ∑ i ∈ Finset.Ico k₀ (n + 1), t i := by
        dsimp [T, C]
        rw [hsplit, Finset.sum_union hdisj]
      linarith
    have htail : ∏ i ∈ Finset.Ico k₀ (n + 1), mulModulus (a i) ^ t i ≤ (1 + ε / 2) ^ (T n - C) := by
      calc ∏ i ∈ Finset.Ico k₀ (n + 1), mulModulus (a i) ^ t i
          ≤ ∏ i ∈ Finset.Ico k₀ (n + 1), (1 + ε / 2) ^ t i := by
            refine finset_prod_le_prod_nonneg _
              (fun i _ ↦ Real.rpow_nonneg (mulModulus_pos (ha i)).le _)
              (fun i hi ↦ ?_)
            have hik₀ : k₀ ≤ i := (Finset.mem_Ico.mp hi).1
            have h1 := hk₀ i hik₀
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (one_le_mulModulus (ha i)))] at h1
            exact Real.rpow_le_rpow (mulModulus_pos (ha i)).le (by linarith) (ht i).le
        _ = (1 + ε / 2) ^ (T n - C) := by
            rw [← Real.rpow_sum_of_pos (by positivity : 0 < 1 + ε / 2), htail_sum]
    exact mul_le_mul hhead htail
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (mulModulus_pos (ha i)).le _)
      (Real.rpow_nonneg (by linarith : 0 ≤ M) _)
  have hpow_bound : (∏ i ∈ Finset.range (n + 1), mulModulus (a i) ^ t i) ^ (1 / T n) ≤
      M ^ (C / T n) * (1 + ε / 2) := by
    have h1 := Real.rpow_le_rpow
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (mulModulus_pos (ha i)).le _)
      hprod_bound (one_div_nonneg.mpr (hT_pos n).le)
    rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by linarith : 0 ≤ M), ← Real.rpow_mul (by positivity : 0 ≤ 1 + ε / 2)] at h1
    have hdiv1 : C * (1 / T n) = C / T n := by ring
    have hdiv2 : (T n - C) * (1 / T n) ≤ 1 := by
      rw [mul_one_div, div_le_one (hT_pos n)]
      linarith
    have hsec : (1 + ε / 2) ^ ((T n - C) * (1 / T n)) ≤ 1 + ε / 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ε / 2) hdiv2
    rw [hdiv1] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsec (Real.rpow_nonneg (by linarith) _))
  have hM_close : M ^ (C / T n) < 1 + ε / (2 * (1 + ε / 2)) := by
    have h1 := hn₁ n hnn₁
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (one_le_mulModulus (hg_pos n)))]
  have hprod_lt : M ^ (C / T n) * (1 + ε / 2) < 1 + ε := by
    have hmul := mul_lt_mul_of_pos_right hM_close (by positivity : 0 < 1 + ε / 2)
    have hcancel : (1 + ε / (2 * (1 + ε / 2))) * (1 + ε / 2) = 1 + ε := by
      field_simp [show (1 + ε / 2 : ℝ) ≠ 0 by positivity]
      ring
    linarith
  linarith

/-- Lemma 2.5: if `(a_n)` is a sequence of positive reals converging to `K > 0` and `(t_n)` is a
sequence of positive reals with `∑_{n=0}^∞ t_n = +∞`, then the weighted geometric means
`(∏_{k=0}^n a_k^{t_k})^{1 / ∑_{k=0}^n t_k}` converge to `K`. -/
theorem tendsto_weighted_geom_mean {a t : ℕ → ℝ} {K : ℝ} (ha : ∀ n, 0 < a n)
    (hlim : Tendsto a atTop (𝓝 K)) (hK : 0 < K) (ht : ∀ n, 0 < t n)
    (hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), t k) atTop atTop) :
    Tendsto (fun n ↦ (∏ k ∈ Finset.range (n + 1), a k ^ t k) ^
      (1 / ∑ k ∈ Finset.range (n + 1), t k)) atTop (𝓝 K) := by
  have hdiv_lim : Tendsto (fun n ↦ a n / K) atTop (𝓝 1) := by
    simpa [div_self hK.ne'] using hlim.div_const K
  have h1 := tendsto_weighted_geom_mean_one (fun n ↦ div_pos (ha n) hK) hdiv_lim ht hsum
  have hmul : Tendsto (fun n ↦ K * ((∏ k ∈ Finset.range (n + 1), (a k / K) ^ t k) ^
      (1 / ∑ k ∈ Finset.range (n + 1), t k))) atTop (𝓝 (K * 1)) :=
    h1.const_mul K
  rw [mul_one] at hmul
  refine hmul.congr fun n ↦ ?_
  let T : ℝ := ∑ k ∈ Finset.range (n + 1), t k
  have hT_pos : 0 < T :=
    Finset.sum_pos (fun k _ ↦ ht k) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  have hprod_eq : ∏ k ∈ Finset.range (n + 1), (a k / K) ^ t k =
      (∏ k ∈ Finset.range (n + 1), a k ^ t k) / (K ^ T) := by
    simp_rw [Real.div_rpow (ha _).le hK.le]
    rw [Finset.prod_div_distrib, ← Real.rpow_sum_of_pos hK]
  rw [hprod_eq, Real.div_rpow (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (ha k).le _)
    (Real.rpow_nonneg hK.le _), ← Real.rpow_mul hK.le, mul_one_div_cancel hT_pos.ne',
    Real.rpow_one, mul_div_cancel₀ _ hK.ne']

end Papers.arxiv_1912_03410
end
