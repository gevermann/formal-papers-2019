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

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_1912_03410.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Unordered Infinite Products

This module formalizes Section 4 of C. Ganesa Moorthy, *Novel Approach to Infinite Products Using
Multiplicative Modulus Function* (`arXiv:1912.03410v1`):

- Unordered convergence of infinite products with positive factors (`HasUnorderedProd`,
  `UnorderedMultipliable`) over arbitrary index types, excluding `0` and `+∞`.
- The Cauchy criterion for unordered products (`unorderedMultipliable_iff_cauchy`).
- Decomposition of an unordered product into factors `> 1` and factors `< 1`
  (`unorderedMultipliable_iff_gt_one_and_lt_one`,
  `UnorderedMultipliable.tprod_eq_mul_gt_one_lt_one`) and countability of the non-unit factors
  (`UnorderedMultipliable.countable_mulSupport`).
- Equivalence of unordered convergence, unordered `m`-absolute convergence, convergence along all
  cofinal directed families of finite subsets, and iterated products over partitions into infinite
  blocks (`unordered_tfae_general`, `unordered_tfae`).
- Equivalence of unordered convergence and `m`-absolute convergence on `ℕ`
  (`unorderedMultipliable_iff_mAbsMultipliable`).

## Main declarations

- `Papers.arxiv_1912_03410.HasUnorderedProd`: unordered convergence of `∏' i, a i` to `p > 0`.
- `Papers.arxiv_1912_03410.UnorderedMultipliable`: existence of a positive unordered limit.
- `Papers.arxiv_1912_03410.unorderedMultipliable_iff_cauchy`: Cauchy criterion for unordered
  products.
- `Papers.arxiv_1912_03410.unorderedMultipliable_iff_gt_one_and_lt_one`: splitting into
  `{i | 1 < a i}` and `{i | a i < 1}`.
- `Papers.arxiv_1912_03410.UnorderedMultipliable.countable_mulSupport`: countability of
  `{i | a i ≠ 1}`.
- `Papers.arxiv_1912_03410.IsCofinalDirected`: cofinal upward-directed sets of finite subsets.
- `Papers.arxiv_1912_03410.unordered_tfae_general`: equivalence of unordered `m`-absolute
  convergence, unordered convergence, and cofinal directed net convergence on arbitrary index
  types.
- `Papers.arxiv_1912_03410.unordered_tfae`: equivalence on `ℕ` including iterated products over
  infinite partitions.
- `Papers.arxiv_1912_03410.unorderedMultipliable_iff_mAbsMultipliable`: equivalence of unordered
  convergence and `m`-absolute convergence on `ℕ`.

## Source correspondence

- `main.tex`, Section 4 (Lemma 4.1, Lemma 4.2, Remark 4.3,
  Theorem 4.4, Remark 4.5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1912_03410

open Filter Finset Function
open scoped Topology

/-! ### Unordered Infinite Products: Definitions and Basic API -/

/-- An unordered infinite product `∏_{i ∈ ι} a_i` of positive real numbers converges to `p > 0`
if the net of finite products `∏ i ∈ E, a i` along `atTop : Filter (Finset ι)` converges to `p`.
Limits `0` and `+∞` are excluded. -/
@[expose] def HasUnorderedProd {ι : Type*} (a : ι → ℝ) (p : ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ 0 < p ∧ HasProd a p

lemma hasUnorderedProd_def {ι : Type*} (a : ι → ℝ) (p : ℝ) :
    HasUnorderedProd a p ↔ (∀ i, 0 < a i) ∧ 0 < p ∧ HasProd a p :=
  Iff.rfl

/-- An unordered infinite product of positive real numbers is multipliable if it converges
unconditionally to some positive real limit. -/
@[expose] def UnorderedMultipliable {ι : Type*} (a : ι → ℝ) : Prop :=
  ∃ p, HasUnorderedProd a p

lemma unorderedMultipliable_def {ι : Type*} (a : ι → ℝ) :
    UnorderedMultipliable a ↔ ∃ p, HasUnorderedProd a p :=
  Iff.rfl

lemma HasUnorderedProd.pos_terms {ι : Type*} {a : ι → ℝ} {p : ℝ}
    (h : HasUnorderedProd a p) (i : ι) : 0 < a i :=
  h.1 i

lemma HasUnorderedProd.pos_limit {ι : Type*} {a : ι → ℝ} {p : ℝ}
    (h : HasUnorderedProd a p) : 0 < p :=
  h.2.1

lemma HasUnorderedProd.hasProd {ι : Type*} {a : ι → ℝ} {p : ℝ}
    (h : HasUnorderedProd a p) : HasProd a p :=
  h.2.2

lemma HasUnorderedProd.multipliable {ι : Type*} {a : ι → ℝ} {p : ℝ}
    (h : HasUnorderedProd a p) : Multipliable a :=
  h.hasProd.multipliable

lemma HasUnorderedProd.unorderedMultipliable {ι : Type*} {a : ι → ℝ} {p : ℝ}
    (h : HasUnorderedProd a p) : UnorderedMultipliable a :=
  ⟨p, h⟩

lemma HasUnorderedProd.unique {ι : Type*} {a : ι → ℝ} {p₁ p₂ : ℝ}
    (h₁ : HasUnorderedProd a p₁) (h₂ : HasUnorderedProd a p₂) : p₁ = p₂ :=
  h₁.hasProd.unique h₂.hasProd

lemma HasUnorderedProd.tprod_eq {ι : Type*} {a : ι → ℝ} {p : ℝ}
    (h : HasUnorderedProd a p) : (∏' i, a i) = p :=
  h.hasProd.tprod_eq

lemma UnorderedMultipliable.hasUnorderedProd {ι : Type*} {a : ι → ℝ}
    (h : UnorderedMultipliable a) : HasUnorderedProd a (∏' i, a i) := by
  obtain ⟨p, hp⟩ := h
  rwa [hp.tprod_eq]

lemma UnorderedMultipliable.pos_terms {ι : Type*} {a : ι → ℝ}
    (h : UnorderedMultipliable a) (i : ι) : 0 < a i :=
  h.hasUnorderedProd.pos_terms i

lemma UnorderedMultipliable.pos_tprod {ι : Type*} {a : ι → ℝ}
    (h : UnorderedMultipliable a) : 0 < ∏' i, a i :=
  h.hasUnorderedProd.pos_limit

lemma UnorderedMultipliable.multipliable {ι : Type*} {a : ι → ℝ}
    (h : UnorderedMultipliable a) : Multipliable a :=
  h.hasUnorderedProd.multipliable

lemma HasUnorderedProd.mul {ι : Type*} {a b : ι → ℝ} {p q : ℝ}
    (ha : HasUnorderedProd a p) (hb : HasUnorderedProd b q) :
    HasUnorderedProd (fun i ↦ a i * b i) (p * q) :=
  ⟨fun i ↦ mul_pos (ha.pos_terms i) (hb.pos_terms i), mul_pos ha.pos_limit hb.pos_limit,
    ha.hasProd.mul hb.hasProd⟩

lemma HasUnorderedProd.inv {ι : Type*} {a : ι → ℝ} {p : ℝ}
    (ha : HasUnorderedProd a p) : HasUnorderedProd (fun i ↦ (a i)⁻¹) p⁻¹ :=
  ⟨fun i ↦ inv_pos.mpr (ha.pos_terms i), inv_pos.mpr ha.pos_limit,
    ha.hasProd.inv₀ ha.pos_limit.ne'⟩

lemma HasUnorderedProd.div {ι : Type*} {a b : ι → ℝ} {p q : ℝ}
    (ha : HasUnorderedProd a p) (hb : HasUnorderedProd b q) :
    HasUnorderedProd (fun i ↦ a i / b i) (p / q) := by
  simpa only [div_eq_mul_inv] using ha.mul hb.inv

lemma UnorderedMultipliable.mul {ι : Type*} {a b : ι → ℝ}
    (ha : UnorderedMultipliable a) (hb : UnorderedMultipliable b) :
    UnorderedMultipliable (fun i ↦ a i * b i) :=
  (ha.hasUnorderedProd.mul hb.hasUnorderedProd).unorderedMultipliable

lemma UnorderedMultipliable.inv {ι : Type*} {a : ι → ℝ}
    (ha : UnorderedMultipliable a) : UnorderedMultipliable (fun i ↦ (a i)⁻¹) :=
  ha.hasUnorderedProd.inv.unorderedMultipliable

private lemma real_finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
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

private lemma real_finset_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using real_finset_prod_le_prod s (fun _ _ ↦ zero_le_one) hf

private lemma real_finset_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    {f : ι → ℝ} (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  have hu : ∏ i ∈ t, f i = (∏ i ∈ s, f i) * ∏ i ∈ t \ s, f i := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    real_finset_one_le_prod _ fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).1
  have hpos : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi ↦ le_trans zero_le_one (hf i (hst hi))
  rw [hu]
  exact le_mul_of_one_le_right hpos h1

lemma HasUnorderedProd.le_of_forall_le {ι : Type*} {a b : ι → ℝ} {p q : ℝ}
    (ha : HasUnorderedProd a p) (hb : HasUnorderedProd b q) (hle : ∀ i, a i ≤ b i) : p ≤ q :=
  le_of_tendsto_of_tendsto' ha.hasProd hb.hasProd fun s ↦
    real_finset_prod_le_prod s (fun i _ ↦ (ha.pos_terms i).le) fun i _ ↦ hle i

lemma equiv_hasUnorderedProd_iff {ι κ : Type*} (e : κ ≃ ι) {a : ι → ℝ} {p : ℝ} :
    HasUnorderedProd (a ∘ e) p ↔ HasUnorderedProd a p := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, h.pos_limit, e.hasProd_iff.mp h.hasProd⟩,
    fun h ↦ ⟨fun k ↦ h.pos_terms (e k), h.pos_limit, e.hasProd_iff.mpr h.hasProd⟩⟩
  simpa using h.pos_terms (e.symm i)

lemma equiv_unorderedMultipliable_iff {ι κ : Type*} (e : κ ≃ ι) {a : ι → ℝ} :
    UnorderedMultipliable (a ∘ e) ↔ UnorderedMultipliable a :=
  exists_congr fun _ ↦ equiv_hasUnorderedProd_iff e

lemma hasUnorderedProd_of_one_le {ι : Type*} {a : ι → ℝ} {p : ℝ}
    (ha : ∀ i, 1 ≤ a i) (hp : HasProd a p) : HasUnorderedProd a p :=
  ⟨fun i ↦ lt_of_lt_of_le zero_lt_one (ha i),
    lt_of_lt_of_le zero_lt_one (ge_of_tendsto' hp fun s ↦ real_finset_one_le_prod s fun i _ ↦ ha i),
    hp⟩

lemma unorderedMultipliable_of_finite {ι : Type*} [Finite ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) : UnorderedMultipliable a := by
  cases nonempty_fintype ι
  exact ⟨∏ i, a i, ha, Finset.prod_pos fun i _ ↦ ha i, hasProd_fintype a⟩

/-- Quotient characterization of unordered convergence: `HasUnorderedProd a p` holds iff
`(∏ i ∈ E, a i) / p → 1` along `atTop : Filter (Finset ι)`. -/
lemma hasUnorderedProd_iff_div_tendsto {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {p : ℝ} (hp : 0 < p) :
    HasUnorderedProd a p ↔ ∀ ε > 0, ∃ F : Finset ι, ∀ E : Finset ι, F ⊆ E →
      |(∏ i ∈ E, a i) / p - 1| < ε := by
  classical
  rw [hasUnorderedProd_def, HasProd, SummationFilter.unconditional_filter]
  refine ⟨fun ⟨_, _, h⟩ ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp h (p * ε) (mul_pos hp hε)
    refine ⟨F, fun E hFE ↦ ?_⟩
    have h1 := hF E hFE
    rw [Real.dist_eq] at h1
    have hdiv : (∏ i ∈ E, a i) / p - 1 = (∏ i ∈ E, a i - p) / p := by
      rw [sub_div, div_self hp.ne']
    rw [hdiv, abs_div, abs_of_pos hp, div_lt_iff₀ hp, mul_comm]
    exact h1
  · refine ⟨ha, hp, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F, hF⟩ := h (ε / p) (div_pos hε hp)
    refine ⟨F, fun E hFE ↦ ?_⟩
    have h1 := hF E hFE
    have hdiv : (∏ i ∈ E, a i) / p - 1 = (∏ i ∈ E, a i - p) / p := by
      rw [sub_div, div_self hp.ne']
    rw [hdiv, abs_div, abs_of_pos hp, div_lt_iff₀ hp] at h1
    rw [Real.dist_eq]
    simpa [div_mul_cancel₀ _ hp.ne'] using h1

/-! ### Cauchy Criterion and Sign Splitting for Unordered Products -/

/-- Cauchy criterion for unordered products of positive reals (Lemma 4.1):
`UnorderedMultipliable a` holds iff for every `ε > 0`, there exists a finite set `F : Finset ι`
such that `|∏ i ∈ E, a i - 1| < ε` for every finite set `E` disjoint from `F`. -/
theorem unorderedMultipliable_iff_cauchy {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    UnorderedMultipliable a ↔
      ∀ ε > 0, ∃ F : Finset ι, ∀ E : Finset ι, Disjoint E F → |∏ i ∈ E, a i - 1| < ε := by
  classical
  constructor
  · rintro ⟨p, hp⟩ ε hε
    have hp_pos : 0 < p := hp.pos_limit
    have hlim : Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, a i) atTop (𝓝 p) := hp.hasProd
    obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hlim (p / 2) (half_pos hp_pos)
    obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp hlim (p * ε / 4) (by positivity)
    refine ⟨F₁ ∪ F₂, fun E hdisj ↦ ?_⟩
    have hF1_sub : F₁ ⊆ F₁ ∪ F₂ := Finset.subset_union_left
    have hF2_sub : F₂ ⊆ F₁ ∪ F₂ := Finset.subset_union_right
    have hFE_sub : F₂ ⊆ (F₁ ∪ F₂) ∪ E := le_trans hF2_sub Finset.subset_union_left
    have hpF_half : p / 2 < ∏ i ∈ F₁ ∪ F₂, a i := by
      have hdist := hF₁ (F₁ ∪ F₂) hF1_sub
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hdist_F : |∏ i ∈ F₁ ∪ F₂, a i - p| < p * ε / 4 := hF₂ (F₁ ∪ F₂) hF2_sub
    have hdist_FE : |∏ i ∈ (F₁ ∪ F₂) ∪ E, a i - p| < p * ε / 4 := hF₂ ((F₁ ∪ F₂) ∪ E) hFE_sub
    have hsub : |∏ i ∈ (F₁ ∪ F₂) ∪ E, a i - ∏ i ∈ F₁ ∪ F₂, a i| < p * ε / 2 := by
      calc |∏ i ∈ (F₁ ∪ F₂) ∪ E, a i - ∏ i ∈ F₁ ∪ F₂, a i|
          = |(∏ i ∈ (F₁ ∪ F₂) ∪ E, a i - p) - (∏ i ∈ F₁ ∪ F₂, a i - p)| := by ring_nf
        _ ≤ |∏ i ∈ (F₁ ∪ F₂) ∪ E, a i - p| + |∏ i ∈ F₁ ∪ F₂, a i - p| := abs_sub _ _
        _ < p * ε / 4 + p * ε / 4 := add_lt_add hdist_FE hdist_F
        _ = p * ε / 2 := by ring
    have hprod_eq : ∏ i ∈ (F₁ ∪ F₂) ∪ E, a i =
        (∏ i ∈ F₁ ∪ F₂, a i) * ∏ i ∈ E, a i :=
      Finset.prod_union hdisj.symm
    have hF_pos : 0 < ∏ i ∈ F₁ ∪ F₂, a i := Finset.prod_pos fun i _ ↦ ha i
    have hdiv_eq : ∏ i ∈ E, a i - 1 =
        (∏ i ∈ (F₁ ∪ F₂) ∪ E, a i - ∏ i ∈ F₁ ∪ F₂, a i) / ∏ i ∈ F₁ ∪ F₂, a i := by
      rw [hprod_eq, sub_div, mul_div_cancel_left₀ _ hF_pos.ne', div_self hF_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hF_pos, div_lt_iff₀ hF_pos]
    calc |∏ i ∈ (F₁ ∪ F₂) ∪ E, a i - ∏ i ∈ F₁ ∪ F₂, a i|
        < p * ε / 2 := hsub
      _ = ε * (p / 2) := by ring
      _ < ε * ∏ i ∈ F₁ ∪ F₂, a i := mul_lt_mul_of_pos_left hpF_half hε
  · intro hcauchy
    obtain ⟨F₁, hF₁⟩ := hcauchy (1 / 2) (by norm_num)
    let M : ℝ := ∏ i ∈ F₁, a i
    have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ ha i
    have hlow : ∀ s : Finset ι, F₁ ⊆ s → (1 / 2 : ℝ) * M ≤ ∏ i ∈ s, a i := by
      intro s hs
      have h1 := hF₁ (s \ F₁) Finset.sdiff_disjoint
      rw [abs_lt] at h1
      have hprod : ∏ i ∈ s, a i = M * ∏ i ∈ s \ F₁, a i := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs]
      rw [hprod]
      nlinarith
    have hupp : ∀ s : Finset ι, F₁ ⊆ s → ∏ i ∈ s, a i ≤ (3 / 2 : ℝ) * M := by
      intro s hs
      have h1 := hF₁ (s \ F₁) Finset.sdiff_disjoint
      rw [abs_lt] at h1
      have hprod : ∏ i ∈ s, a i = M * ∏ i ∈ s \ F₁, a i := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs]
      rw [hprod]
      nlinarith
    have hcauchy_net : CauchySeq (fun s : Finset ι ↦ ∏ i ∈ s, a i) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hB_pos : 0 < (3 / 2 : ℝ) * M := by positivity
      obtain ⟨F₂, hF₂⟩ := hcauchy ((ε / 2) / ((3 / 2 : ℝ) * M)) (div_pos (half_pos hε) hB_pos)
      refine ⟨F₁ ∪ F₂, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
      have hstep : ∀ s : Finset ι, F₁ ∪ F₂ ⊆ s → s ⊆ s₁ ∪ s₂ →
          |∏ i ∈ s₁ ∪ s₂, a i - ∏ i ∈ s, a i| < ε / 2 := by
        intro s hs hs_sub
        have hprod_eq : ∏ i ∈ s₁ ∪ s₂, a i - ∏ i ∈ s, a i =
            (∏ i ∈ s, a i) * (∏ i ∈ (s₁ ∪ s₂) \ s, a i - 1) := by
          have hu : ∏ i ∈ s₁ ∪ s₂, a i = (∏ i ∈ s, a i) * ∏ i ∈ (s₁ ∪ s₂) \ s, a i := by
            rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs_sub]
          rw [hu]
          ring
        have hdisj : Disjoint ((s₁ ∪ s₂) \ s) F₂ :=
          Finset.disjoint_of_subset_right (le_trans Finset.subset_union_right hs)
            Finset.sdiff_disjoint
        have hs_pos : 0 < ∏ i ∈ s, a i := Finset.prod_pos fun i _ ↦ ha i
        rw [hprod_eq, abs_mul, abs_of_pos hs_pos]
        calc (∏ i ∈ s, a i) * |∏ i ∈ (s₁ ∪ s₂) \ s, a i - 1|
            ≤ ((3 / 2 : ℝ) * M) * |∏ i ∈ (s₁ ∪ s₂) \ s, a i - 1| :=
              mul_le_mul_of_nonneg_right
                (hupp s (le_trans Finset.subset_union_left hs)) (abs_nonneg _)
          _ < ((3 / 2 : ℝ) * M) * ((ε / 2) / ((3 / 2 : ℝ) * M)) :=
              mul_lt_mul_of_pos_left (hF₂ _ hdisj) hB_pos
          _ = ε / 2 := mul_div_cancel₀ _ hB_pos.ne'
      rw [Real.dist_eq]
      calc |∏ i ∈ s₁, a i - ∏ i ∈ s₂, a i|
          = |(∏ i ∈ s₁ ∪ s₂, a i - ∏ i ∈ s₂, a i) - (∏ i ∈ s₁ ∪ s₂, a i - ∏ i ∈ s₁, a i)| := by
            ring_nf
        _ ≤ |∏ i ∈ s₁ ∪ s₂, a i - ∏ i ∈ s₂, a i| + |∏ i ∈ s₁ ∪ s₂, a i - ∏ i ∈ s₁, a i| :=
            abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add
            (hstep s₂ hs₂ Finset.subset_union_right)
            (hstep s₁ hs₁ Finset.subset_union_left)
        _ = ε := add_halves ε
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy_net
    have hp_ge : (1 / 2 : ℝ) * M ≤ p :=
      ge_of_tendsto hp (Filter.eventually_atTop.mpr ⟨F₁, hlow⟩)
    exact ⟨p, ha, lt_of_lt_of_le (by positivity) hp_ge, hp⟩

/-- Decomposition of an unordered infinite product into factors strictly greater than `1` and
factors strictly less than `1` (Lemma 4.2): `UnorderedMultipliable a` holds iff the restricted
products over `{i | 1 < a i}` and `{i | a i < 1}` both converge unconditionally. -/
theorem unorderedMultipliable_iff_gt_one_and_lt_one {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    UnorderedMultipliable a ↔
      UnorderedMultipliable (fun x : {i : ι | 1 < a i} ↦ a x.1) ∧
        UnorderedMultipliable (fun x : {i : ι | a i < 1} ↦ a x.1) := by
  classical
  let I₁ : Set ι := {i : ι | 1 < a i}
  let I₂ : Set ι := {i : ι | a i < 1}
  constructor
  · intro hunord
    refine ⟨?_, ?_⟩
    · rw [unorderedMultipliable_iff_cauchy fun x : I₁ ↦ ha x.1]
      intro ε hε
      obtain ⟨F, hF⟩ := (unorderedMultipliable_iff_cauchy ha).mp hunord ε hε
      refine ⟨F.subtype (· ∈ I₁), fun E hdisj ↦ ?_⟩
      have hdisj' : Disjoint (E.map ⟨Subtype.val, Subtype.val_injective⟩) F := by
        rw [Finset.disjoint_left] at hdisj ⊢
        intro x hx hxF
        rcases Finset.mem_map.mp hx with ⟨y, hyE, rfl⟩
        exact hdisj hyE (Finset.mem_subtype.mpr hxF)
      simpa using hF _ hdisj'
    · rw [unorderedMultipliable_iff_cauchy fun x : I₂ ↦ ha x.1]
      intro ε hε
      obtain ⟨F, hF⟩ := (unorderedMultipliable_iff_cauchy ha).mp hunord ε hε
      refine ⟨F.subtype (· ∈ I₂), fun E hdisj ↦ ?_⟩
      have hdisj' : Disjoint (E.map ⟨Subtype.val, Subtype.val_injective⟩) F := by
        rw [Finset.disjoint_left] at hdisj ⊢
        intro x hx hxF
        rcases Finset.mem_map.mp hx with ⟨y, hyE, rfl⟩
        exact hdisj hyE (Finset.mem_subtype.mpr hxF)
      simpa using hF _ hdisj'
  · rintro ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    have hdisj : Disjoint I₁ I₂ := by
      rw [Set.disjoint_left]
      intro i hi1 hi2
      have h1 : 1 < a i := hi1
      have h2 : a i < 1 := hi2
      linarith
    have hsupp : Function.mulSupport a ⊆ I₁ ∪ I₂ := by
      intro i hi
      rw [Function.mem_mulSupport] at hi
      rcases lt_trichotomy (a i) 1 with hlt | heq | hgt
      · exact Or.inr hlt
      · exact absurd heq hi
      · exact Or.inl hgt
    have hprod12 : HasProd (fun x : ↑(I₁ ∪ I₂) ↦ a x.1) (p₁ * p₂) :=
      hp₁.hasProd.mul_disjoint hdisj hp₂.hasProd
    exact ⟨p₁ * p₂, ha, mul_pos hp₁.pos_limit hp₂.pos_limit,
      (hasProd_subtype_iff_of_mulSupport_subset hsupp).mp hprod12⟩

/-- Product factorization identity (Lemma 4.2): when `UnorderedMultipliable a` holds,
`∏' i, a i = (∏' x : {i | 1 < a i}, a x.1) * (∏' x : {i | a i < 1}, a x.1)`. -/
theorem UnorderedMultipliable.tprod_eq_mul_gt_one_lt_one {ι : Type*} {a : ι → ℝ}
    (ha : UnorderedMultipliable a) :
    (∏' i, a i) =
      (∏' x : {i : ι | 1 < a i}, a x.1) * (∏' x : {i : ι | a i < 1}, a x.1) := by
  obtain ⟨h1, h2⟩ := (unorderedMultipliable_iff_gt_one_and_lt_one ha.pos_terms).mp ha
  let I₁ : Set ι := {i : ι | 1 < a i}
  let I₂ : Set ι := {i : ι | a i < 1}
  have hdisj : Disjoint I₁ I₂ := by
    rw [Set.disjoint_left]
    intro i hi1 hi2
    have hlt1 : 1 < a i := hi1
    have hlt2 : a i < 1 := hi2
    linarith
  have hsupp : Function.mulSupport a ⊆ I₁ ∪ I₂ := by
    intro i hi
    rw [Function.mem_mulSupport] at hi
    rcases lt_trichotomy (a i) 1 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact absurd heq hi
    · exact Or.inl hgt
  have hprod12 : HasProd (fun x : ↑(I₁ ∪ I₂) ↦ a x.1)
      ((∏' x : I₁, a x.1) * (∏' x : I₂, a x.1)) :=
    h1.hasUnorderedProd.hasProd.mul_disjoint hdisj h2.hasUnorderedProd.hasProd
  exact ((hasProd_subtype_iff_of_mulSupport_subset hsupp).mp hprod12).tprod_eq

/-! ### Countability of Non-Unit Factors (Remark 4.3) -/

private lemma UnorderedMultipliable.finite_gt_one_add_inv {ι : Type*} {a : ι → ℝ}
    (ha : UnorderedMultipliable a) (n : ℕ) :
    {i : ι | 1 + 1 / ((n : ℝ) + 1) < a i}.Finite := by
  classical
  have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨F, hF⟩ := (unorderedMultipliable_iff_cauchy ha.pos_terms).mp ha _ hε
  refine F.finite_toSet.subset fun i hi ↦ ?_
  by_contra hiF
  have h1 := hF {i} (Finset.disjoint_singleton_left.mpr hiF)
  rw [Finset.prod_singleton, abs_lt] at h1
  have hgt : 1 + 1 / ((n : ℝ) + 1) < a i := hi
  linarith

private lemma UnorderedMultipliable.finite_lt_one_sub_inv {ι : Type*} {a : ι → ℝ}
    (ha : UnorderedMultipliable a) (n : ℕ) :
    {i : ι | a i < 1 - 1 / ((n : ℝ) + 1)}.Finite := by
  classical
  have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨F, hF⟩ := (unorderedMultipliable_iff_cauchy ha.pos_terms).mp ha _ hε
  refine F.finite_toSet.subset fun i hi ↦ ?_
  by_contra hiF
  have h1 := hF {i} (Finset.disjoint_singleton_left.mpr hiF)
  rw [Finset.prod_singleton, abs_lt] at h1
  have hlt : a i < 1 - 1 / ((n : ℝ) + 1) := hi
  linarith

/-- Countability of factors strictly greater than `1` (Remark 4.3). -/
theorem UnorderedMultipliable.countable_gt_one {ι : Type*} {a : ι → ℝ}
    (ha : UnorderedMultipliable a) : {i : ι | 1 < a i}.Countable := by
  have hunion : {i : ι | 1 < a i} = ⋃ n : ℕ, {i : ι | 1 + 1 / ((n : ℝ) + 1) < a i} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hi
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (a i - 1))
      refine ⟨n, ?_⟩
      have hsub : 0 < a i - 1 := sub_pos.mpr hi
      have hn' : 1 / ((n : ℝ) + 1) < a i - 1 := by
        rw [one_div_lt (by positivity) hsub]
        linarith
      linarith
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hunion]
  exact Set.countable_iUnion fun n ↦ (ha.finite_gt_one_add_inv n).countable

/-- Countability of factors strictly less than `1` (Remark 4.3). -/
theorem UnorderedMultipliable.countable_lt_one {ι : Type*} {a : ι → ℝ}
    (ha : UnorderedMultipliable a) : {i : ι | a i < 1}.Countable := by
  have hunion : {i : ι | a i < 1} = ⋃ n : ℕ, {i : ι | a i < 1 - 1 / ((n : ℝ) + 1)} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hi
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - a i))
      refine ⟨n, ?_⟩
      have hsub : 0 < 1 - a i := sub_pos.mpr hi
      have hn' : 1 / ((n : ℝ) + 1) < 1 - a i := by
        rw [one_div_lt (by positivity) hsub]
        linarith
      linarith
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hunion]
  exact Set.countable_iUnion fun n ↦ (ha.finite_lt_one_sub_inv n).countable

/-- Countability of the multiplicative support `{i | a i ≠ 1}` of an unordered multipliable
family (Remark 4.3). -/
theorem UnorderedMultipliable.countable_mulSupport {ι : Type*} {a : ι → ℝ}
    (ha : UnorderedMultipliable a) : (Function.mulSupport a).Countable := by
  have hsub : Function.mulSupport a ⊆ {i : ι | 1 < a i} ∪ {i : ι | a i < 1} := by
    intro i hi
    rw [Function.mem_mulSupport] at hi
    rcases lt_trichotomy (a i) 1 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact absurd heq hi
    · exact Or.inl hgt
  exact (ha.countable_gt_one.union ha.countable_lt_one).mono hsub

/-! ### Cofinal Directed Nets and Main Equivalences (Theorem 4.4) -/

/-- A collection `D` of finite subsets of `ι` is cofinal directed if it is nonempty, upward-directed
under inclusion (`⊆`), and cofinal in `Finset ι` (every finite subset `E` is contained in some
`F ∈ D`). -/
@[expose] def IsCofinalDirected {ι : Type*} (D : Set (Finset ι)) : Prop :=
  D.Nonempty ∧ DirectedOn (· ⊆ ·) D ∧ ∀ E : Finset ι, ∃ F ∈ D, E ⊆ F

lemma isCofinalDirected_def {ι : Type*} (D : Set (Finset ι)) :
    IsCofinalDirected D ↔
      D.Nonempty ∧ DirectedOn (· ⊆ ·) D ∧ ∀ E : Finset ι, ∃ F ∈ D, E ⊆ F :=
  Iff.rfl

lemma isCofinalDirected_univ (ι : Type*) :
    IsCofinalDirected (Set.univ : Set (Finset ι)) := by
  classical
  refine ⟨⟨∅, trivial⟩, fun s _ t _ ↦ ⟨s ∪ t, trivial, Finset.subset_union_left,
    Finset.subset_union_right⟩, fun E ↦ ⟨E, trivial, Finset.Subset.rfl⟩⟩

private lemma tendsto_subtype_val_cofinal {ι : Type*} {D : Set (Finset ι)}
    (hD : IsCofinalDirected D) :
    Tendsto (Subtype.val : D → Finset ι) atTop atTop := by
  have : Nonempty D := hD.1.to_subtype
  have : IsDirectedOrder D :=
    ⟨fun ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ ↦
      let ⟨F₃, hF₃, h1, h2⟩ := hD.2.1 F₁ hF₁ F₂ hF₂
      ⟨⟨F₃, hF₃⟩, h1, h2⟩⟩
  rw [tendsto_atTop]
  intro E
  obtain ⟨F₀, hF₀, hEF₀⟩ := hD.2.2 E
  exact Filter.eventually_atTop.mpr ⟨⟨F₀, hF₀⟩, fun F hF ↦ le_trans hEF₀ hF⟩

/-- Every cofinal directed net of finite partial products of an unordered multipliable family
converges to `∏' i, a i` (Theorem 4.4(d)). -/
theorem UnorderedMultipliable.tendsto_cofinalDirected {ι : Type*} {a : ι → ℝ}
    (ha : UnorderedMultipliable a) {D : Set (Finset ι)} (hD : IsCofinalDirected D) :
    Tendsto (fun F : D ↦ ∏ i ∈ F.1, a i) atTop (𝓝 (∏' i, a i)) :=
  ha.hasUnorderedProd.hasProd.comp (tendsto_subtype_val_cofinal hD)

/-- Every cofinal directed net of finite partial products of multiplicative moduli converges to
`∏' i, mulModulus (a i)` when `UnorderedMultipliable (fun i ↦ mulModulus (a i))` holds
(Theorem 4.4(c)). -/
theorem UnorderedMultipliable.tendsto_cofinalDirected_mulModulus {ι : Type*} {a : ι → ℝ}
    (hm : UnorderedMultipliable (fun i ↦ mulModulus (a i))) {D : Set (Finset ι)}
    (hD : IsCofinalDirected D) :
    Tendsto (fun F : D ↦ ∏ i ∈ F.1, mulModulus (a i)) atTop (𝓝 (∏' i, mulModulus (a i))) :=
  hm.tendsto_cofinalDirected hD

private lemma unorderedMultipliable_of_forall_cofinalDirected {ι : Type*} {a : ι → ℝ}
    (ha : ∀ i, 0 < a i)
    (hD : ∀ D : Set (Finset ι), IsCofinalDirected D →
      ∃ p > 0, Tendsto (fun F : D ↦ ∏ i ∈ F.1, a i) atTop (𝓝 p)) :
    UnorderedMultipliable a := by
  obtain ⟨p, hp_pos, hp_lim⟩ := hD Set.univ (isCofinalDirected_univ ι)
  refine ⟨p, ha, hp_pos, ?_⟩
  have hcomp : Tendsto (fun s : Finset ι ↦ (⟨s, trivial⟩ : (Set.univ : Set (Finset ι))))
      atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro ⟨F₀, _⟩
    exact Filter.eventually_atTop.mpr ⟨F₀, fun E hFE ↦ hFE⟩
  exact hp_lim.comp hcomp

private lemma unorderedMultipliable_mulModulus_iff {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    UnorderedMultipliable (fun i ↦ mulModulus (a i)) ↔ UnorderedMultipliable a := by
  constructor
  · intro hm
    rw [unorderedMultipliable_iff_cauchy ha]
    intro ε hε
    obtain ⟨F, hF⟩ := (unorderedMultipliable_iff_cauchy
      (fun i ↦ mulModulus_pos (ha i))).mp hm ε hε
    refine ⟨F, fun E hdisj ↦ ?_⟩
    have h1 := hF E hdisj
    have hge : 1 ≤ ∏ i ∈ E, mulModulus (a i) :=
      real_finset_one_le_prod E fun i _ ↦ one_le_mulModulus (ha i)
    rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h1
    have hpos_m : 0 < ∏ i ∈ E, mulModulus (a i) :=
      Finset.prod_pos fun i _ ↦ mulModulus_pos (ha i)
    have hupp : ∏ i ∈ E, a i ≤ ∏ i ∈ E, mulModulus (a i) :=
      prod_le_prod_mulModulus E fun i _ ↦ ha i
    have hlow : (∏ i ∈ E, mulModulus (a i))⁻¹ ≤ ∏ i ∈ E, a i :=
      inv_prod_mulModulus_le E fun i _ ↦ ha i
    rw [abs_lt]
    refine ⟨?_, by linarith⟩
    have hinv_gt : 1 - ε < (∏ i ∈ E, mulModulus (a i))⁻¹ := by
      rw [← one_div, lt_div_iff₀ hpos_m]
      nlinarith
    linarith
  · intro hunord
    obtain ⟨h1, h2⟩ := (unorderedMultipliable_iff_gt_one_and_lt_one ha).mp hunord
    let I₁ : Set ι := {i : ι | 1 < a i}
    let I₂ : Set ι := {i : ι | a i < 1}
    have hm1 : HasProd ((fun i ↦ mulModulus (a i)) ∘ (↑) : I₁ → ℝ) (∏' x : I₁, a x.1) := by
      have hcongr : ((fun i ↦ mulModulus (a i)) ∘ (↑) : I₁ → ℝ) = fun x : I₁ ↦ a x.1 := by
        ext x
        exact mulModulus_eq_of_one_le (le_of_lt x.2)
      rw [hcongr]
      exact h1.hasUnorderedProd.hasProd
    have hm2 : HasProd ((fun i ↦ mulModulus (a i)) ∘ (↑) : I₂ → ℝ) (∏' x : I₂, (a x.1)⁻¹) := by
      have hcongr : ((fun i ↦ mulModulus (a i)) ∘ (↑) : I₂ → ℝ) = fun x : I₂ ↦ (a x.1)⁻¹ := by
        ext x
        exact mulModulus_eq_of_le_one (ha x.1) (le_of_lt x.2)
      rw [hcongr]
      exact h2.inv.hasUnorderedProd.hasProd
    have hdisj : Disjoint I₁ I₂ := by
      rw [Set.disjoint_left]
      intro i hi1 hi2
      have hlt1 : 1 < a i := hi1
      have hlt2 : a i < 1 := hi2
      linarith
    have hsupp : Function.mulSupport (fun i ↦ mulModulus (a i)) ⊆ I₁ ∪ I₂ := by
      intro i hi
      rw [Function.mem_mulSupport, ne_eq, mulModulus_eq_one_iff (ha i)] at hi
      rcases lt_trichotomy (a i) 1 with hlt | heq | hgt
      · exact Or.inr hlt
      · exact absurd heq hi
      · exact Or.inl hgt
    have hprod12 : HasProd (fun x : ↑(I₁ ∪ I₂) ↦ mulModulus (a x.1))
        ((∏' x : I₁, a x.1) * (∏' x : I₂, (a x.1)⁻¹)) :=
      hm1.mul_disjoint hdisj hm2
    exact ⟨_, fun i ↦ mulModulus_pos (ha i),
      mul_pos h1.pos_tprod h2.inv.pos_tprod,
      (hasProd_subtype_iff_of_mulSupport_subset hsupp).mp hprod12⟩

/-- Equivalence of unordered `m`-absolute convergence, unordered convergence, and cofinal directed
net convergence over an arbitrary index type `ι` (Theorem 4.4(a)–(d)). -/
theorem unordered_tfae_general {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    List.TFAE [
      UnorderedMultipliable (fun i ↦ mulModulus (a i)),
      UnorderedMultipliable a,
      ∀ D : Set (Finset ι), IsCofinalDirected D →
        ∃ q > 0, Tendsto (fun F : D ↦ ∏ i ∈ F.1, mulModulus (a i)) atTop (𝓝 q),
      ∀ D : Set (Finset ι), IsCofinalDirected D →
        ∃ p > 0, Tendsto (fun F : D ↦ ∏ i ∈ F.1, a i) atTop (𝓝 p)
    ] := by
  have hab : UnorderedMultipliable (fun i ↦ mulModulus (a i)) ↔ UnorderedMultipliable a :=
    unorderedMultipliable_mulModulus_iff ha
  have hac : UnorderedMultipliable (fun i ↦ mulModulus (a i)) ↔
      ∀ D : Set (Finset ι), IsCofinalDirected D →
        ∃ q > 0, Tendsto (fun F : D ↦ ∏ i ∈ F.1, mulModulus (a i)) atTop (𝓝 q) :=
    ⟨fun hm D hD ↦ ⟨_, hm.pos_tprod, hm.tendsto_cofinalDirected_mulModulus hD⟩,
      unorderedMultipliable_of_forall_cofinalDirected fun i ↦ mulModulus_pos (ha i)⟩
  have hbd : UnorderedMultipliable a ↔
      ∀ D : Set (Finset ι), IsCofinalDirected D →
        ∃ p > 0, Tendsto (fun F : D ↦ ∏ i ∈ F.1, a i) atTop (𝓝 p) :=
    ⟨fun hunord D hD ↦ ⟨_, hunord.pos_tprod, hunord.tendsto_cofinalDirected hD⟩,
      unorderedMultipliable_of_forall_cofinalDirected ha⟩
  apply List.tfae_of_forall (b := UnorderedMultipliable a)
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact hab
  · exact Iff.rfl
  · exact hac.symm.trans hab
  · exact hbd.symm

/-! ### Partitions into Infinite Blocks on `ℕ` (Theorem 4.4(e)) -/

private noncomputable def natInfiniteEquiv {s : Set ℕ} (hs : s.Infinite) : ℕ ≃ s := by
  classical
  have : Infinite s := hs.to_subtype
  let : Denumerable s := Nat.Subtype.denumerable s
  exact (Denumerable.eqv s).symm

private lemma rect_prod_eq_finset_prod {a : ℕ → ℝ} {J : ℕ → Set ℕ}
    (hdisj : Pairwise (Disjoint on J)) (e : ∀ i, ℕ ≃ J i) (S : Finset ℕ) (N : ℕ) :
    (∏ i ∈ S, partialProd (fun j ↦ a (e i j)) N) =
      ∏ n ∈ S.biUnion (fun i ↦ (Finset.range (N + 1)).image (fun j ↦ (e i j).1)), a n := by
  classical
  have hdisj_bi : (S : Set ℕ).PairwiseDisjoint
      (fun i ↦ (Finset.range (N + 1)).image (fun j ↦ (e i j).1)) := by
    intro i _ k _ hik
    change Disjoint ((Finset.range (N + 1)).image (fun j ↦ (e i j).1))
      ((Finset.range (N + 1)).image (fun j ↦ (e k j).1))
    rw [Finset.disjoint_left]
    intro x hxi hxk
    rcases Finset.mem_image.mp hxi with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hxk with ⟨j₂, _, h_eq⟩
    have hmem1 : (e i j₁).1 ∈ J i := (e i j₁).2
    have hmem2 : (e i j₁).1 ∈ J k := h_eq ▸ (e k j₂).2
    exact Set.disjoint_left.mp (hdisj hik) hmem1 hmem2
  rw [Finset.prod_biUnion hdisj_bi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hinj : Function.Injective (fun j ↦ (e i j).1) :=
    Subtype.val_injective.comp (e i).injective
  rw [Finset.prod_image hinj.injOn, partialProd_def]

/-- Forward implication of Theorem 4.4(e): if `a : ℕ → ℝ` is unordered multipliable, then for
every partition `ℕ = ⋃ i, J i` into pairwise disjoint infinite sets and every family of bijections
`e i : ℕ ≃ J i`, each block product `∏_{j=0}^∞ a (e i j)` converges sequentially and the outer
product `∏_{i=0}^∞ (∏_{j=0}^∞ a (e i j))` converges sequentially to `∏' n, a n`. -/
theorem UnorderedMultipliable.hasSeqProd_partition {a : ℕ → ℝ} (ha : UnorderedMultipliable a)
    {J : ℕ → Set ℕ} (hdisj : Pairwise (Disjoint on J)) (huniv : (⋃ i, J i) = Set.univ)
    (e : ∀ i, ℕ ≃ J i) :
    (∀ i, SeqMultipliable (fun j ↦ a (e i j))) ∧
      HasSeqProd (fun i ↦ seqProd (fun j ↦ a (e i j))) (∏' n, a n) := by
  classical
  have ha_pos : ∀ n, 0 < a n := ha.pos_terms
  have hm : UnorderedMultipliable (fun n ↦ mulModulus (a n)) :=
    (unorderedMultipliable_mulModulus_iff ha_pos).mpr ha
  have hm_cauchy := (unorderedMultipliable_iff_cauchy
    (fun n ↦ mulModulus_pos (ha_pos n))).mp hm
  have hinner_mabs : ∀ i, MAbsMultipliable (fun j ↦ a (e i j)) := by
    intro i
    refine ⟨fun j ↦ ha_pos (e i j), ?_⟩
    rw [hasSeqProd_iff_cauchy fun j ↦ mulModulus_pos (ha_pos (e i j))]
    intro ε hε
    obtain ⟨F, hF⟩ := hm_cauchy ε hε
    have hinj : Function.Injective (fun j ↦ (e i j).1) :=
      Subtype.val_injective.comp (e i).injective
    let preF : Finset ℕ := F.preimage (fun j ↦ (e i j).1) hinj.injOn
    refine ⟨preF.sup id + 1, fun m n hm_le hmn ↦ ?_⟩
    have hdisj_img : Disjoint ((Finset.Icc m n).image (fun j ↦ (e i j).1)) F := by
      rw [Finset.disjoint_left]
      intro x hx hxF
      rcases Finset.mem_image.mp hx with ⟨j, hjIcc, rfl⟩
      have hj_pre : j ∈ preF := Finset.mem_preimage.mpr hxF
      have hj_le : j ≤ preF.sup id := Finset.le_sup (f := id) hj_pre
      have hm_j : m ≤ j := (Finset.mem_Icc.mp hjIcc).1
      omega
    have hprod_eq : ∏ k ∈ Finset.Icc m n, mulModulus (a (e i k)) =
        ∏ x ∈ (Finset.Icc m n).image (fun j ↦ (e i j).1), mulModulus (a x) := by
      rw [Finset.prod_image hinj.injOn]
    rw [hprod_eq]
    exact hF _ hdisj_img
  have hinner_seq : ∀ i, SeqMultipliable (fun j ↦ a (e i j)) := fun i ↦
    (hinner_mabs i).seqMultipliable
  let M : ℕ → ℝ := fun i ↦ seqProd (fun j ↦ mulModulus (a (e i j)))
  let P : ℕ → ℝ := fun i ↦ seqProd (fun j ↦ a (e i j))
  have hM_ge : ∀ i, 1 ≤ M i := by
    intro i
    have hlim := (hinner_mabs i).seqMultipliable_mulModulus.hasSeqProd.tendsto
    refine ge_of_tendsto' hlim fun N ↦ ?_
    exact real_finset_one_le_prod _ fun j _ ↦ one_le_mulModulus (ha_pos (e i j))
  have hP_pos : ∀ i, 0 < P i := fun i ↦ (hinner_seq i).pos_seqProd
  have hP_bounds : ∀ i, (M i)⁻¹ ≤ P i ∧ P i ≤ M i := fun i ↦
    (hinner_mabs i).inv_seqProd_le_and_le_seqProd
  have hM_seq : SeqMultipliable M := by
    rw [hasSeqProd_iff_cauchy fun i ↦ lt_of_lt_of_le zero_lt_one (hM_ge i)]
    intro ε hε
    obtain ⟨F, hF⟩ := hm_cauchy (ε / 2) (half_pos hε)
    have hex_idx : ∀ x : ℕ, ∃ i, x ∈ J i := fun x ↦ by
      have hx : x ∈ (⋃ i, J i) := huniv.symm ▸ Set.mem_univ x
      exact Set.mem_iUnion.mp hx
    let IF : Finset ℕ := F.image (fun x ↦ Classical.choose (hex_idx x))
    refine ⟨IF.sup id + 1, fun m n hm_le hmn ↦ ?_⟩
    have hlim_prod : Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m n,
        partialProd (fun j ↦ mulModulus (a (e i j))) N)
        atTop (𝓝 (∏ i ∈ Finset.Icc m n, M i)) :=
      tendsto_finsetProd (Finset.Icc m n) fun i _ ↦
        (hinner_mabs i).seqMultipliable_mulModulus.hasSeqProd.tendsto
    have hbound_N : ∀ N, ∏ i ∈ Finset.Icc m n,
        partialProd (fun j ↦ mulModulus (a (e i j))) N ≤ 1 + ε / 2 := by
      intro N
      rw [rect_prod_eq_finset_prod hdisj e (a := fun k ↦ mulModulus (a k))]
      set E_N := (Finset.Icc m n).biUnion
        (fun i ↦ (Finset.range (N + 1)).image (fun j ↦ (e i j).1))
      have hdisj_EN : Disjoint E_N F := by
        rw [Finset.disjoint_left]
        intro x hxEN hxF
        rcases Finset.mem_biUnion.mp hxEN with ⟨i, hiIcc, hxi⟩
        rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩
        have hmem_i : (e i j).1 ∈ J i := (e i j).2
        have hmem_c : (e i j).1 ∈ J (Classical.choose (hex_idx (e i j).1)) :=
          Classical.choose_spec (hex_idx (e i j).1)
        have hi_eq : i = Classical.choose (hex_idx (e i j).1) := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) hmem_i hmem_c
        have hi_IF : i ∈ IF := by
          rw [hi_eq]
          exact Finset.mem_image_of_mem _ hxF
        have hi_le : i ≤ IF.sup id := Finset.le_sup (f := id) hi_IF
        have hm_i : m ≤ i := (Finset.mem_Icc.mp hiIcc).1
        omega
      have h1 := hF E_N hdisj_EN
      rw [abs_lt] at h1
      linarith
    have hle_lim : ∏ i ∈ Finset.Icc m n, M i ≤ 1 + ε / 2 :=
      le_of_tendsto' hlim_prod hbound_N
    have hge_lim : 1 ≤ ∏ i ∈ Finset.Icc m n, M i :=
      real_finset_one_le_prod _ fun i _ ↦ hM_ge i
    rw [abs_of_nonneg (sub_nonneg.mpr hge_lim)]
    linarith
  have hP_mabs : MAbsMultipliable P := by
    refine ⟨hP_pos, ?_⟩
    rw [hasSeqProd_iff_cauchy fun i ↦ mulModulus_pos (hP_pos i)]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := (hasSeqProd_iff_cauchy
      (fun i ↦ lt_of_lt_of_le zero_lt_one (hM_ge i))).mp hM_seq ε hε
    refine ⟨n₀, fun m n hm_le hmn ↦ ?_⟩
    have h1 := hn₀ m n hm_le hmn
    have hge_M : 1 ≤ ∏ i ∈ Finset.Icc m n, M i :=
      real_finset_one_le_prod _ fun i _ ↦ hM_ge i
    rw [abs_of_nonneg (sub_nonneg.mpr hge_M)] at h1
    have hle_PM : ∀ i, mulModulus (P i) ≤ M i := by
      intro i
      rw [mulModulus_le_iff (hP_pos i) (hM_ge i)]
      exact hP_bounds i
    have hprod_le : ∏ i ∈ Finset.Icc m n, mulModulus (P i) ≤ ∏ i ∈ Finset.Icc m n, M i :=
      real_finset_prod_le_prod _ (fun i _ ↦ (mulModulus_pos (hP_pos i)).le) fun i _ ↦ hle_PM i
    have hge_mP : 1 ≤ ∏ i ∈ Finset.Icc m n, mulModulus (P i) :=
      real_finset_one_le_prod _ fun i _ ↦ one_le_mulModulus (hP_pos i)
    rw [abs_of_nonneg (sub_nonneg.mpr hge_mP)]
    linarith
  refine ⟨hinner_seq, hP_pos, ha.pos_tprod, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp ha.hasUnorderedProd.hasProd (ε / 2) (half_pos hε)
  have hex_pair : ∀ x : ℕ, ∃ p : ℕ × ℕ, (e p.1 p.2).1 = x := by
    intro x
    have hx : x ∈ (⋃ i, J i) := huniv.symm ▸ Set.mem_univ x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact ⟨(i, (e i).symm ⟨x, hxi⟩), by simp⟩
  let m₀ : ℕ := F₀.sup (fun x ↦ (Classical.choose (hex_pair x)).1)
  let N₀ : ℕ := F₀.sup (fun x ↦ (Classical.choose (hex_pair x)).2)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hlim_N : Tendsto (fun N ↦ ∏ i ∈ Finset.range (m + 1),
      partialProd (fun j ↦ a (e i j)) N) atTop (𝓝 (partialProd P m)) := by
    rw [partialProd_def]
    exact tendsto_finsetProd (Finset.range (m + 1)) fun i _ ↦ (hinner_seq i).hasSeqProd.tendsto
  have hclose_N : ∀ᶠ N in atTop,
      dist (∏ i ∈ Finset.range (m + 1), partialProd (fun j ↦ a (e i j)) N) (∏' n, a n) < ε / 2 := by
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    rw [rect_prod_eq_finset_prod hdisj e]
    refine hF₀ _ fun x hxF₀ ↦ ?_
    rw [Finset.mem_biUnion]
    set p := Classical.choose (hex_pair x)
    have hp_eq : (e p.1 p.2).1 = x := Classical.choose_spec (hex_pair x)
    have hp1 : p.1 ≤ m₀ := Finset.le_sup (f := fun y ↦ (Classical.choose (hex_pair y)).1) hxF₀
    have hp2 : p.2 ≤ N₀ := Finset.le_sup (f := fun y ↦ (Classical.choose (hex_pair y)).2) hxF₀
    refine ⟨p.1, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨p.2, ?_, hp_eq⟩⟩
    exact Finset.mem_range.mpr (by omega)
  have hdist_le : dist (partialProd P m) (∏' n, a n) ≤ ε / 2 :=
    le_of_tendsto (hlim_N.dist tendsto_const_nhds) (hclose_N.mono fun _ h ↦ h.le)
  exact lt_of_le_of_lt hdist_le (half_lt_self hε)

private lemma not_seqMultipliable_of_one_le_unbounded {b : ℕ → ℝ}
    (hunbdd : ¬ ∃ M, ∀ n, partialProd b n ≤ M) : ¬ SeqMultipliable b := by
  intro hseq
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp hseq.hasSeqProd.tendsto 1 zero_lt_one
  let M : ℝ := max (seqProd b + 1)
    (Finset.sup' (Finset.range (L + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩ (partialProd b))
  refine hunbdd ⟨M, fun n ↦ ?_⟩
  by_cases hn : n ≤ L
  · exact le_trans (Finset.le_sup' (partialProd b)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
  · push Not at hn
    have h1 := hL n hn.le
    rw [Real.dist_eq, abs_lt] at h1
    exact le_trans (by linarith) (le_max_left _ _)

private lemma exists_infinite_divergent_subseq_of_gt_one {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hinf : {n : ℕ | 1 < a n}.Infinite)
    (hnot : ¬ UnorderedMultipliable (fun x : {n : ℕ | 1 < a n} ↦ a x.1)) :
    ∃ (J₀ : Set ℕ) (e₀ : ℕ ≃ J₀), J₀.Infinite ∧ J₀ᶜ.Infinite ∧
      ¬ SeqMultipliable (fun j ↦ a (e₀ j)) := by
  let I₁ : Set ℕ := {n : ℕ | 1 < a n}
  let φ : ℕ ≃ I₁ := natInfiniteEquiv hinf
  let b : ℕ → ℝ := fun k ↦ a (φ k).1
  have hb_gt : ∀ k, 1 < b k := fun k ↦ (φ k).2
  have hb_ge : ∀ k, 1 ≤ b k := fun k ↦ (hb_gt k).le
  have hb_unbdd : ¬ ∃ M, ∀ N, partialProd b N ≤ M := by
    rintro ⟨M, hM⟩
    have hseq : SeqMultipliable b := seqMultipliable_of_monotone_bddAbove hb_ge ⟨M, hM⟩
    have hunord_b : UnorderedMultipliable b := by
      refine ⟨seqProd b, fun k ↦ lt_of_lt_of_le zero_lt_one (hb_ge k), hseq.pos_seqProd, ?_⟩
      change Tendsto (fun s : Finset ℕ ↦ ∏ k ∈ s, b k) atTop (𝓝 (seqProd b))
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hseq.hasSeqProd.tendsto ε hε
      refine ⟨Finset.range (N₀ + 1), fun E hFE ↦ ?_⟩
      let N := max N₀ (E.sup id)
      have hE_sub : E ⊆ Finset.range (N + 1) := by
        intro k hk
        rw [Finset.mem_range]
        have hk_sup : k ≤ E.sup id := Finset.le_sup (f := id) hk
        have hsup_le : E.sup id ≤ N := le_max_right _ _
        omega
      have hle1 : partialProd b N₀ ≤ ∏ k ∈ E, b k := by
        rw [partialProd_def]
        exact real_finset_prod_le_prod_of_subset hFE fun k _ ↦ hb_ge k
      have hle2 : ∏ k ∈ E, b k ≤ partialProd b N := by
        rw [partialProd_def]
        exact real_finset_prod_le_prod_of_subset hE_sub fun k _ ↦ hb_ge k
      have h1 := hN₀ N₀ le_rfl
      have h2 := hN₀ N (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
      constructor <;> linarith
    exact hnot ((equiv_unorderedMultipliable_iff φ).mp hunord_b)
  let b_even : ℕ → ℝ := fun k ↦ b (2 * k)
  let b_odd : ℕ → ℝ := fun k ↦ b (2 * k + 1)
  have hsplit_prod : ∀ N, partialProd b (2 * N + 1) =
      partialProd b_even N * partialProd b_odd N := by
    intro N
    induction N with
    | zero => simp [b_even, b_odd, partialProd_succ]
    | succ N ih =>
      dsimp [b_even, b_odd] at ih ⊢
      rw [show 2 * (N + 1) + 1 = (2 * N + 1 + 1) + 1 by omega,
        partialProd_succ, partialProd_succ, ih, partialProd_succ, partialProd_succ,
        show 2 * (N + 1) = 2 * N + 1 + 1 by omega]
      ring
  have hunbdd_either : (¬ ∃ M, ∀ N, partialProd b_even N ≤ M) ∨
      (¬ ∃ M, ∀ N, partialProd b_odd N ≤ M) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := hboth
    have hM1_pos : 0 < M₁ := lt_of_lt_of_le (partialProd_pos (fun k ↦ ha _) 0) (hM₁ 0)
    have hM2_pos : 0 < M₂ := lt_of_lt_of_le (partialProd_pos (fun k ↦ ha _) 0) (hM₂ 0)
    refine hb_unbdd ⟨M₁ * M₂, fun n ↦ ?_⟩
    have hmono : Monotone (partialProd b) := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      rw [partialProd_succ]
      exact le_mul_of_one_le_right (partialProd_pos (fun j ↦ ha _) k).le (hb_ge (k + 1))
    calc partialProd b n ≤ partialProd b (2 * n + 1) := hmono (by omega)
      _ = partialProd b_even n * partialProd b_odd n := hsplit_prod n
      _ ≤ M₁ * M₂ := mul_le_mul (hM₁ n) (hM₂ n)
          (partialProd_pos (fun k ↦ ha _) n).le hM1_pos.le
  have hinj_even : Function.Injective (fun k ↦ (φ (2 * k)).1) :=
    Subtype.val_injective.comp (φ.injective.comp fun _ _ h ↦ by omega)
  have hinj_odd : Function.Injective (fun k ↦ (φ (2 * k + 1)).1) :=
    Subtype.val_injective.comp (φ.injective.comp fun _ _ h ↦ by omega)
  rcases hunbdd_either with hev_unbdd | hodd_unbdd
  · let J₀ : Set ℕ := Set.range (fun k ↦ (φ (2 * k)).1)
    let e₀ : ℕ ≃ J₀ := Equiv.ofInjective _ hinj_even
    have hJ₀_inf : J₀.Infinite := Set.infinite_range_of_injective hinj_even
    have hJ₀c_inf : J₀ᶜ.Infinite := by
      refine (Set.infinite_range_of_injective hinj_odd).mono ?_
      rintro _ ⟨k, rfl⟩ ⟨m, hm⟩
      have heq := φ.injective (Subtype.ext hm)
      omega
    exact ⟨J₀, e₀, hJ₀_inf, hJ₀c_inf, not_seqMultipliable_of_one_le_unbounded hev_unbdd⟩
  · let J₀ : Set ℕ := Set.range (fun k ↦ (φ (2 * k + 1)).1)
    let e₀ : ℕ ≃ J₀ := Equiv.ofInjective _ hinj_odd
    have hJ₀_inf : J₀.Infinite := Set.infinite_range_of_injective hinj_odd
    have hJ₀c_inf : J₀ᶜ.Infinite := by
      refine (Set.infinite_range_of_injective hinj_even).mono ?_
      rintro _ ⟨k, rfl⟩ ⟨m, hm⟩
      have heq := φ.injective (Subtype.ext hm)
      omega
    exact ⟨J₀, e₀, hJ₀_inf, hJ₀c_inf, not_seqMultipliable_of_one_le_unbounded hodd_unbdd⟩

private lemma extend_partition_from_block {J₀ : Set ℕ} (e₀ : ℕ ≃ J₀) (hJ₀c : J₀ᶜ.Infinite) :
    ∃ (J : ℕ → Set ℕ) (e : ∀ i, ℕ ≃ J i),
      Pairwise (Disjoint on J) ∧ (⋃ i, J i) = Set.univ ∧ (∀ i, (J i).Infinite) ∧
      ∀ j, (e 0 j).1 = (e₀ j).1 := by
  let ψ : ℕ ≃ (J₀ᶜ : Set ℕ) := natInfiniteEquiv hJ₀c
  let J : ℕ → Set ℕ
    | 0 => J₀
    | i + 1 => Set.range (fun j ↦ (ψ (Nat.pair i j)).1)
  have hinj_block : ∀ i, Function.Injective (fun j ↦ (ψ (Nat.pair i j)).1) := fun i ↦
    Subtype.val_injective.comp (ψ.injective.comp (Nat.pairEquiv.injective.comp
      (Prod.mk_right_injective i)))
  have hdisj : Pairwise (Disjoint on J) := by
    intro i k hik
    rcases i with _ | i <;> rcases k with _ | k
    · exact absurd rfl hik
    · change Disjoint J₀ (Set.range (fun j ↦ (ψ (Nat.pair k j)).1))
      rw [Set.disjoint_left]
      rintro x hx0 ⟨j, rfl⟩
      exact (ψ (Nat.pair k j)).2 hx0
    · change Disjoint (Set.range (fun j ↦ (ψ (Nat.pair i j)).1)) J₀
      rw [Set.disjoint_left]
      rintro x ⟨j, rfl⟩ hxk
      exact (ψ (Nat.pair i j)).2 hxk
    · change Disjoint (Set.range (fun j ↦ (ψ (Nat.pair i j)).1))
        (Set.range (fun j ↦ (ψ (Nat.pair k j)).1))
      rw [Set.disjoint_left]
      rintro _ ⟨j₁, rfl⟩ ⟨j₂, h_eq⟩
      have hp := Nat.pair_eq_pair.mp (ψ.injective (Subtype.ext h_eq))
      exact hik (congrArg Nat.succ hp.1.symm)
  have huniv : (⋃ i, J i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ J₀
    · exact ⟨0, hx⟩
    · let y : (J₀ᶜ : Set ℕ) := ⟨x, hx⟩
      let p := Nat.unpair (ψ.symm y)
      refine ⟨p.1 + 1, p.2, ?_⟩
      change (ψ (Nat.pair p.1 p.2)).1 = x
      rw [Nat.pair_unpair]
      simp [y]
  have hinf : ∀ i, (J i).Infinite
    | 0 => Set.infinite_coe_iff.mp (e₀.infinite_iff.mp inferInstance)
    | i + 1 => Set.infinite_range_of_injective (hinj_block i)
  let e : ∀ i, ℕ ≃ J i
    | 0 => e₀
    | i + 1 => Equiv.ofInjective _ (hinj_block i)
  exact ⟨J, e, hdisj, huniv, hinf, fun _ ↦ rfl⟩

/-- Converse implication of Theorem 4.4(e): if for every partition `ℕ = ⋃ i, J i` into pairwise
disjoint infinite sets and every family of bijections `e i : ℕ ≃ J i`, each inner product
converges and the outer product converges to some positive real `p`, then `UnorderedMultipliable a`
holds (and every such outer product equals `∏' n, a n`). -/
theorem unorderedMultipliable_of_partition {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpart : ∀ (J : ℕ → Set ℕ), Pairwise (Disjoint on J) → (⋃ i, J i) = Set.univ →
      (∀ i, (J i).Infinite) → ∀ (e : ∀ i, ℕ ≃ J i),
      ∃ p > 0, (∀ i, SeqMultipliable (fun j ↦ a (e i j))) ∧
        HasSeqProd (fun i ↦ seqProd (fun j ↦ a (e i j))) p) :
    UnorderedMultipliable a := by
  by_contra hnot
  have hsplit := mt (unorderedMultipliable_iff_gt_one_and_lt_one ha).mpr hnot
  rw [not_and_or] at hsplit
  rcases hsplit with hnot1 | hnot2
  · have hinf1 : {n : ℕ | 1 < a n}.Infinite := by
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have : Finite {n : ℕ | 1 < a n} := hfin.to_subtype
      exact hnot1 (unorderedMultipliable_of_finite fun x ↦ ha x.1)
    obtain ⟨J₀, e₀, _, hJ₀c, hdiv0⟩ := exists_infinite_divergent_subseq_of_gt_one ha hinf1 hnot1
    obtain ⟨J, e, hdisj, huniv, hinf, he0⟩ := extend_partition_from_block e₀ hJ₀c
    obtain ⟨_, _, hinner, _⟩ := hpart J hdisj huniv hinf e
    have h0 := hinner 0
    have hfun : (fun j ↦ a (e 0 j)) = fun j ↦ a (e₀ j) := funext fun j ↦ congrArg a (he0 j)
    rw [hfun] at h0
    exact hdiv0 h0
  · let b : ℕ → ℝ := fun n ↦ (a n)⁻¹
    have hb : ∀ n, 0 < b n := fun n ↦ inv_pos.mpr (ha n)
    have hnot2' : ¬ UnorderedMultipliable (fun x : {n : ℕ | 1 < b n} ↦ b x.1) := by
      intro hunord_b
      let eqv : {n : ℕ | a n < 1} ≃ {n : ℕ | 1 < b n} :=
        Equiv.subtypeEquivRight fun n ↦ by simp [b, one_lt_inv₀ (ha n)]
      have hconv : UnorderedMultipliable (fun x : {n : ℕ | a n < 1} ↦ b x.1) :=
        (equiv_unorderedMultipliable_iff eqv).mpr hunord_b
      have hinv := hconv.inv
      have hinv_eq : (fun x : {n : ℕ | a n < 1} ↦ (b x.1)⁻¹) =
          fun x : {n : ℕ | a n < 1} ↦ a x.1 := by
        ext x
        simp [b]
      rw [hinv_eq] at hinv
      exact hnot2 hinv
    have hinf2 : {n : ℕ | 1 < b n}.Infinite := by
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have : Finite {n : ℕ | 1 < b n} := hfin.to_subtype
      exact hnot2' (unorderedMultipliable_of_finite fun x ↦ hb x.1)
    obtain ⟨J₀, e₀, _, hJ₀c, hdiv0⟩ := exists_infinite_divergent_subseq_of_gt_one hb hinf2 hnot2'
    obtain ⟨J, e, hdisj, huniv, hinf, he0⟩ := extend_partition_from_block e₀ hJ₀c
    obtain ⟨_, _, hinner, _⟩ := hpart J hdisj huniv hinf e
    have h0 := (hinner 0).hasSeqProd.inv.seqMultipliable
    have hfun : (fun j ↦ (a (e 0 j))⁻¹) = fun j ↦ b (e₀ j) :=
      funext fun j ↦ congrArg b (he0 j)
    rw [hfun] at h0
    exact hdiv0 h0

/-- Full equivalence of unordered `m`-absolute convergence, unordered convergence, cofinal directed
net convergence, and iterated products over all partitions into infinite blocks on `ℕ`
(Theorem 4.4(a)–(e)). -/
theorem unordered_tfae {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    List.TFAE [
      UnorderedMultipliable (fun n ↦ mulModulus (a n)),
      UnorderedMultipliable a,
      ∀ D : Set (Finset ℕ), IsCofinalDirected D →
        ∃ q > 0, Tendsto (fun F : D ↦ ∏ n ∈ F.1, mulModulus (a n)) atTop (𝓝 q),
      ∀ D : Set (Finset ℕ), IsCofinalDirected D →
        ∃ p > 0, Tendsto (fun F : D ↦ ∏ n ∈ F.1, a n) atTop (𝓝 p),
      ∀ (J : ℕ → Set ℕ), Pairwise (Disjoint on J) → (⋃ i, J i) = Set.univ →
        (∀ i, (J i).Infinite) → ∀ (e : ∀ i, ℕ ≃ J i),
        (∀ i, SeqMultipliable (fun j ↦ a (e i j))) ∧
          HasSeqProd (fun i ↦ seqProd (fun j ↦ a (e i j))) (∏' n, a n)
    ] := by
  have hgen := unordered_tfae_general ha
  have hbe : UnorderedMultipliable a ↔
      ∀ (J : ℕ → Set ℕ), Pairwise (Disjoint on J) → (⋃ i, J i) = Set.univ →
        (∀ i, (J i).Infinite) → ∀ (e : ∀ i, ℕ ≃ J i),
        (∀ i, SeqMultipliable (fun j ↦ a (e i j))) ∧
          HasSeqProd (fun i ↦ seqProd (fun j ↦ a (e i j))) (∏' n, a n) := by
    refine ⟨fun hunord J hdisj huniv _ e ↦ hunord.hasSeqProd_partition hdisj huniv e, ?_⟩
    intro hpart
    apply unorderedMultipliable_of_partition ha
    intro J hdisj huniv hinf e
    obtain ⟨h1, h2⟩ := hpart J hdisj huniv hinf e
    exact ⟨∏' n, a n, h2.pos_limit, h1, h2⟩
  apply List.tfae_of_forall (b := UnorderedMultipliable a)
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact hgen.out 1 2
  · exact Iff.rfl
  · exact hgen.out 3 2
  · exact hgen.out 4 2
  · exact hbe.symm

/-! ### Equivalence with `m`-Absolute Convergence and Rearrangements on `ℕ` (Remark 4.5) -/

private lemma unorderedMultipliable_iff_seqMultipliable_of_one_le {c : ℕ → ℝ}
    (hc : ∀ n, 1 ≤ c n) : UnorderedMultipliable c ↔ SeqMultipliable c := by
  have hc_pos : ∀ n, 0 < c n := fun n ↦ lt_of_lt_of_le zero_lt_one (hc n)
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, hc_pos, hp.pos_limit, ?_⟩
    have hlim := hp.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
    exact hlim.congr fun n ↦ (partialProd_def c n).symm
  · intro hseq
    refine ⟨seqProd c, hc_pos, hseq.pos_seqProd, ?_⟩
    change Tendsto (fun s : Finset ℕ ↦ ∏ k ∈ s, c k) atTop (𝓝 (seqProd c))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hseq.hasSeqProd.tendsto ε hε
    refine ⟨Finset.range (N₀ + 1), fun E hFE ↦ ?_⟩
    let N := max N₀ (E.sup id)
    have hE_sub : E ⊆ Finset.range (N + 1) := by
      intro k hk
      rw [Finset.mem_range]
      have hk_sup : k ≤ E.sup id := Finset.le_sup (f := id) hk
      have hsup_le : E.sup id ≤ N := le_max_right _ _
      omega
    have hle1 : partialProd c N₀ ≤ ∏ k ∈ E, c k := by
      rw [partialProd_def]
      exact real_finset_prod_le_prod_of_subset hFE fun k _ ↦ hc k
    have hle2 : ∏ k ∈ E, c k ≤ partialProd c N := by
      rw [partialProd_def]
      exact real_finset_prod_le_prod_of_subset hE_sub fun k _ ↦ hc k
    have h1 := hN₀ N₀ le_rfl
    have h2 := hN₀ N (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    constructor <;> linarith

/-- Equivalence of unordered convergence and `m`-absolute convergence on `ℕ` (Remark 4.5). -/
theorem unorderedMultipliable_iff_mAbsMultipliable (a : ℕ → ℝ) :
    UnorderedMultipliable a ↔ MAbsMultipliable a := by
  rw [mAbsMultipliable_iff]
  constructor
  · intro hunord
    have ha : ∀ n, 0 < a n := hunord.pos_terms
    have hm_unord : UnorderedMultipliable (fun n ↦ mulModulus (a n)) :=
      (unorderedMultipliable_mulModulus_iff ha).mpr hunord
    exact ⟨ha, (unorderedMultipliable_iff_seqMultipliable_of_one_le
      (fun n ↦ one_le_mulModulus (ha n))).mp hm_unord⟩
  · rintro ⟨ha, hm_seq⟩
    have hm_unord : UnorderedMultipliable (fun n ↦ mulModulus (a n)) :=
      (unorderedMultipliable_iff_seqMultipliable_of_one_le
        (fun n ↦ one_le_mulModulus (ha n))).mpr hm_seq
    exact (unorderedMultipliable_mulModulus_iff ha).mp hm_unord

/-- Value equality between unordered and sequential products on `ℕ` (Remark 4.5): when
`UnorderedMultipliable a` holds, `∏' n, a n = seqProd a`. -/
theorem UnorderedMultipliable.tprod_eq_seqProd {a : ℕ → ℝ} (ha : UnorderedMultipliable a) :
    (∏' n, a n) = seqProd a := by
  have hseq : HasSeqProd a (∏' n, a n) := by
    refine ⟨ha.pos_terms, ha.pos_tprod, ?_⟩
    have hlim := ha.hasUnorderedProd.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
    exact hlim.congr fun n ↦ (partialProd_def a n).symm
  exact hseq.seqProd_eq.symm

/-- Rearrangement invariance of unordered multipliable sequences on `ℕ` (Remark 4.5(f)): for any
permutation `σ : ℕ ≃ ℕ`, the rearranged product `∏_{n=0}^∞ a (σ n)` converges sequentially to
`∏' n, a n`. -/
theorem UnorderedMultipliable.hasSeqProd_comp_equiv {a : ℕ → ℝ} (ha : UnorderedMultipliable a)
    (σ : ℕ ≃ ℕ) : HasSeqProd (a ∘ σ) (∏' n, a n) := by
  have hcomp : UnorderedMultipliable (a ∘ σ) := (equiv_unorderedMultipliable_iff σ).mpr ha
  have hval : (∏' n, (a ∘ σ) n) = ∏' n, a n := σ.tprod_eq a
  rw [← hval]
  have hseq : HasSeqProd (a ∘ σ) (∏' n, (a ∘ σ) n) := by
    refine ⟨hcomp.pos_terms, hcomp.pos_tprod, ?_⟩
    have hlim := hcomp.hasUnorderedProd.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
    exact hlim.congr fun n ↦ (partialProd_def (a ∘ σ) n).symm
  exact hseq

end Papers.arxiv_1912_03410
end
