module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_1910_09208.Partitions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1910_09208.ProbIneq

/-!
# `K_{r+1}`-Free Subgraphs Containing a Monochromatic Star

This module formalizes Section 6.5 (Lemma 6.8)
of Balogh and Samotij, *An efficient container lemma* (`arXiv:1910.09208v2`), together with shared
star-graph and Janson-counting helpers reused in `MonochromaticMatching.lean`:

1. **Star and `K_{r+1}`-free star-graph carriers** (`starGraphOn`, `krFreeStarGraphs`): canonical
   simple-graph carriers for a star `K_{1, D}` centered at `v` with leaf set `L`, and the finite
   family of subgraphs `G ≤ completePartiteGraph parts` with `G ⊔ S` `K_{r+1}`-free and
   `deg_G(v, Q) ≥ D` for all `Q ∈ parts \ {P}`.
2. **Combinatorial and Janson counting helpers**: fiberwise agreement counts on product finsets,
   geometric-ratio sum bounds, and reduction from subset-avoidance probability bounds to powers of
   `2`.
3. **Monochromatic star upper bound** (`lemma_Kr_free_large_degree`,
   Lemma 6.8, and `lemma_Kr_free_large_degree_starGraphOn`): bounds
   `(krFreeStarGraphs r D parts P v S).card` from above by `2 ^ (e(K_parts) - D^2 / (8 * r^2))`.

## Main declarations

- `Papers.arxiv_1910_09208.starGraphOn`,
  `Papers.arxiv_1910_09208.starGraphOn_def`,
  `Papers.arxiv_1910_09208.starGraphOn_adj`,
  `Papers.arxiv_1910_09208.starGraphOn_adj_of_notMem`: star graph centered at `v` with leaf
  set `L`.
- `Papers.arxiv_1910_09208.krFreeStarGraphs`,
  `Papers.arxiv_1910_09208.krFreeStarGraphs_def`,
  `Papers.arxiv_1910_09208.mem_krFreeStarGraphs_iff`,
  `Papers.arxiv_1910_09208.mem_krFreeStarGraphs_iff_exists_subset`: finite family of subgraphs
  `G ≤ completePartiteGraph parts` with `G ⊔ S` `K_{r+1}`-free and `deg_G(v, Q) ≥ D` on all
  `Q ∈ parts.erase P`.
- `Papers.arxiv_1910_09208.lemma_Kr_free_large_degree`,
  `Papers.arxiv_1910_09208.lemma_Kr_free_large_degree_starGraphOn`: upper bound on
  `(krFreeStarGraphs r D parts P v S).card` (Lemma 6.8).

## Source correspondence

`balogh2020.tex` (`arXiv:1910.09208v2`):
- Section 6.5 / Lemma 6.8:
  `Papers.arxiv_1910_09208.lemma_Kr_free_large_degree`,
  `Papers.arxiv_1910_09208.lemma_Kr_free_large_degree_starGraphOn`.


## Implementation notes

In the proof of Lemma 6.8, the informal proof states "Expose `G` on all
the edges of `K_Π` that have an endpoint in `P`"; since edges between `V(K_{1, D}) \ {v} ⊆ P` and
`⋃_{Q ∈ Π \ {P}} Q` belong to the copies of `K_r` in `𝒦`, our proof exposes only the edges of
`K_Π` incident to the centre vertex `v`, leaving all edges of every `K ∈ 𝒦` unexposed and
independent. We also handle `r = 1` (where any leaf edge of `S` already yields a `K_2` in `G ⊔ S`)
and `r = 2` (where `Δ = 0`) separately from `r ≥ 3` so Janson's inequality is invoked with `0 < Δ`.
-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset SimpleGraph

/-! ### 1. Star and Star-Constrained Graph Families -/

section GraphCarriers

/-- The star graph on `V` centered at `v` with leaf set `L`. -/
def starGraphOn {V : Type*} (v : V) (L : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y ↦ x = v ∧ y ∈ L

/-- Definitional unfolding of `starGraphOn`. -/
lemma starGraphOn_def {V : Type*} (v : V) (L : Finset V) :
    starGraphOn v L = SimpleGraph.fromRel fun x y ↦ x = v ∧ y ∈ L :=
  rfl

/-- Adjacency characterization for `starGraphOn`. -/
@[simp, grind =]
lemma starGraphOn_adj {V : Type*} (v : V) (L : Finset V) (x y : V) :
    (starGraphOn v L).Adj x y ↔ x ≠ y ∧ ((x = v ∧ y ∈ L) ∨ (y = v ∧ x ∈ L)) :=
  SimpleGraph.fromRel_adj _ x y

/-- Decidable adjacency instance for `starGraphOn`. -/
instance instDecidableRelStarGraphOnAdj {V : Type*} (v : V) (L : Finset V) [DecidableEq V] :
    DecidableRel (starGraphOn v L).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ((x = v ∧ y ∈ L) ∨ (y = v ∧ x ∈ L))))

/-- When `v ∉ L`, adjacency in `starGraphOn v L` simplifies to
`(x = v ∧ y ∈ L) ∨ (y = v ∧ x ∈ L)`. -/
lemma starGraphOn_adj_of_notMem {V : Type*} {v : V} {L : Finset V} (hv : v ∉ L) (x y : V) :
    (starGraphOn v L).Adj x y ↔ (x = v ∧ y ∈ L) ∨ (y = v ∧ x ∈ L) := by
  rw [starGraphOn_adj, and_iff_right_iff_imp]
  rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact fun h ↦ hv (h ▸ ‹_›)

/-- The finite family of subgraphs `G ≤ completePartiteGraph parts` on `Fin n` such that `G ⊔ S` is
`K_{r+1}`-free and `v` has at least `D` `G`-neighbors in every part `Q ∈ parts.erase P`. -/
noncomputable def krFreeStarGraphs {n : ℕ} (r D : ℕ) (parts : Finset (Finset (Fin n)))
    (P : Finset (Fin n)) (v : Fin n) (S : SimpleGraph (Fin n)) :
    Finset (SimpleGraph (Fin n)) :=
  @Finset.filter (SimpleGraph (Fin n))
    (fun G ↦ G ≤ completePartiteGraph parts ∧ (G ⊔ S).CliqueFree (r + 1) ∧
      ∀ Q ∈ parts.erase P,
        D ≤ (@Finset.filter (Fin n) (G.Adj v) (Classical.decPred _) Q).card)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `krFreeStarGraphs`. -/
lemma krFreeStarGraphs_def {n : ℕ} (r D : ℕ) (parts : Finset (Finset (Fin n)))
    (P : Finset (Fin n)) (v : Fin n) (S : SimpleGraph (Fin n)) :
    krFreeStarGraphs r D parts P v S =
      @Finset.filter (SimpleGraph (Fin n))
        (fun G ↦ G ≤ completePartiteGraph parts ∧ (G ⊔ S).CliqueFree (r + 1) ∧
          ∀ Q ∈ parts.erase P,
            D ≤ (@Finset.filter (Fin n) (G.Adj v) (Classical.decPred _) Q).card)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `krFreeStarGraphs` via filtered neighborhood cardinality. -/
@[simp, grind =]
lemma mem_krFreeStarGraphs_iff {n r D : ℕ} {parts : Finset (Finset (Fin n))}
    {P : Finset (Fin n)} {v : Fin n} {S : SimpleGraph (Fin n)}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G ∈ krFreeStarGraphs r D parts P v S ↔
      G ≤ completePartiteGraph parts ∧ (G ⊔ S).CliqueFree (r + 1) ∧
        ∀ Q ∈ parts.erase P, D ≤ (Q.filter (G.Adj v)).card := by
  dsimp only [krFreeStarGraphs]
  rw [@Finset.mem_filter _ _ (Classical.decPred _), and_iff_right (Finset.mem_univ G)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun Q _ ↦ ?_
  have hfilt : @Finset.filter (Fin n) (G.Adj v) (Classical.decPred _) Q = Q.filter (G.Adj v) := by
    ext u
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]
  rw [hfilt]

/-- Instance-free membership characterization for `krFreeStarGraphs` via `D`-element neighbor
subsets in each part `Q ∈ parts.erase P`. -/
lemma mem_krFreeStarGraphs_iff_exists_subset {n r D : ℕ} {parts : Finset (Finset (Fin n))}
    {P : Finset (Fin n)} {v : Fin n} {S G : SimpleGraph (Fin n)} :
    G ∈ krFreeStarGraphs r D parts P v S ↔
      G ≤ completePartiteGraph parts ∧ (G ⊔ S).CliqueFree (r + 1) ∧
        ∀ Q ∈ parts.erase P, ∃ N ⊆ Q, N.card = D ∧ ∀ u ∈ N, G.Adj v u := by
  classical
  rw [mem_krFreeStarGraphs_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun Q _ ↦ ?_
  constructor
  · intro hD
    obtain ⟨N, hNsub, hNcard⟩ := Finset.exists_subset_card_eq hD
    exact ⟨N, hNsub.trans (Finset.filter_subset _ _), hNcard,
      fun u hu ↦ (Finset.mem_filter.mp (hNsub hu)).2⟩
  · rintro ⟨N, hNQ, rfl, hNadj⟩
    exact Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr ⟨hNQ hu, hNadj u hu⟩

end GraphCarriers

/-! ### 2. Counting, Exponential, and Sum Helpers -/

section Helpers

private lemma exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
  nlinarith [Real.log_two_lt_d9]

/-- Rewrites `(1 / 2) ^ (a - b)` as `(1 / 2) ^ a * 2 ^ b` when `b ≤ a`. -/
lemma half_pow_sub {a b : ℕ} (hab : b ≤ a) :
    (1 / 2 : ℝ) ^ (a - b) = (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ b := by
  have h1 : (1 / 2 : ℝ) ^ (a - b) * (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  have h2 : (1 / 2 : ℝ) ^ b * (2 : ℝ) ^ b = 1 := by rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ (a - b)
      = (1 / 2 : ℝ) ^ (a - b) * ((1 / 2 : ℝ) ^ b * (2 : ℝ) ^ b) := by rw [h2, mul_one]
    _ = ((1 / 2 : ℝ) ^ (a - b) * (1 / 2 : ℝ) ^ b) * (2 : ℝ) ^ b := by ring
    _ = (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ b := by rw [h1]

/-- Discrete monotonicity along adjacent steps from `a` to `b`. -/
lemma nat_le_of_step_le {a b : ℕ} {g : ℕ → ℝ} (hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b → g k ≤ g (k + 1)) : g a ≤ g b := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) fun m hm1 hm2 ↦ hstep m hm1 (by omega)).trans
        (hstep k (by omega) (by omega))

private lemma sum_range_half_pow_le_two :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2
  | 0 => by norm_num
  | m + 1 => by
    rw [Finset.sum_range_succ']
    have hmul : ∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ (x + 1) =
        (1 / 2 : ℝ) * ∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [sum_range_half_pow_le_two m, hmul]

/-- If consecutive terms decrease by at least a factor of `1 / 2` on `Icc a b`, the sum over
`Icc a b` is at most `2 * f a`. -/
lemma sum_Icc_le_two_mul_of_ratio_half {a b : ℕ} {f : ℕ → ℝ} (hf0 : 0 ≤ f a)
    (hstep : ∀ k, a ≤ k → k < b → f (k + 1) ≤ (1 / 2 : ℝ) * f k) :
    ∑ k ∈ Finset.Icc a b, f k ≤ 2 * f a := by
  rcases lt_or_ge b a with hlt | hle
  · rw [Finset.Icc_eq_empty (not_le_of_gt hlt), Finset.sum_empty]; linarith
  · have hbound : ∀ d : ℕ, a + d ≤ b → f (a + d) ≤ (1 / 2 : ℝ) ^ d * f a := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        calc f (a + (d + 1)) = f ((a + d) + 1) := by ring_nf
          _ ≤ (1 / 2 : ℝ) * f (a + d) := hstep (a + d) (by omega) (by omega)
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d * f a) := by gcongr; exact ih (by omega)
          _ = (1 / 2 : ℝ) ^ (d + 1) * f a := by ring
    have hbij : ∑ k ∈ Finset.Icc a b, f k = ∑ j ∈ Finset.range (b + 1 - a), f (a + j) :=
      Finset.sum_bij (fun k _ ↦ k - a)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by
          rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)
    rw [hbij]
    calc ∑ j ∈ Finset.range (b + 1 - a), f (a + j)
        ≤ ∑ j ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ j * f a :=
          Finset.sum_le_sum fun j hj ↦ hbound j (by rw [Finset.mem_range] at hj; omega)
      _ = (∑ j ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ j) * f a := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * f a := mul_le_mul_of_nonneg_right (sum_range_half_pow_le_two _) hf0

/-- Non-diagonal unordered pairs in `Sym2 V` are determined by their `2`-element `toFinset`. -/
lemma sym2_eq_of_toFinset_eq {V : Type*} [DecidableEq V] {e₁ e₂ : Sym2 V}
    (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) (heq : e₁.toFinset = e₂.toFinset) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  rw [Sym2.mk_isDiag_iff] at h₁ h₂
  have ha : a ∈ ({c, d} : Finset V) := by
    rw [← Sym2.toFinset_mk_eq, ← heq, Sym2.toFinset_mk_eq]; simp
  have hb : b ∈ ({c, d} : Finset V) := by
    rw [← Sym2.toFinset_mk_eq, ← heq, Sym2.toFinset_mk_eq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [Sym2.eq_iff]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- The finset of indices `i : ι` on which two functions `f, g : ι → V` agree. -/
def agreeSet {ι V : Type*} [Fintype ι] [DecidableEq V] (f g : ι → V) : Finset ι :=
  Finset.univ.filter fun i ↦ f i = g i

/-- Definitional unfolding of `agreeSet`. -/
lemma agreeSet_def {ι V : Type*} [Fintype ι] [DecidableEq V] (f g : ι → V) :
    agreeSet f g = Finset.univ.filter fun i ↦ f i = g i :=
  rfl

/-- Membership characterization for `agreeSet`. -/
@[simp, grind =]
lemma mem_agreeSet_iff {ι V : Type*} [Fintype ι] [DecidableEq V] {f g : ι → V} {i : ι} :
    i ∈ agreeSet f g ↔ f i = g i := by
  simp [agreeSet]

/-- Any function agrees with itself on all of `Finset.univ`. -/
@[simp]
lemma agreeSet_self {ι V : Type*} [Fintype ι] [DecidableEq V] (f : ι → V) :
    agreeSet f f = Finset.univ := by
  ext i; simp

/-- Two functions `f, g : ι → V` whose agreement set has cardinality `Fintype.card ι` are equal. -/
lemma agreeSet_eq_univ_of_card_eq {ι V : Type*} [Fintype ι] [DecidableEq V]
    {f g : ι → V} (h : (agreeSet f g).card = Fintype.card ι) : f = g := by
  have heq : agreeSet f g = Finset.univ := Finset.eq_univ_of_card (agreeSet f g) h
  funext i
  exact mem_agreeSet_iff.mp (heq ▸ Finset.mem_univ i)

/-- Upper bound on the number of `g ∈ Fintype.piFinset M` agreeing with `f` on exactly `k`
coordinates. -/
lemma card_filter_agree_eq_le {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (M : ι → Finset V) (f : ι → V) (k : ℕ) :
    #((Fintype.piFinset M).filter fun g ↦ (agreeSet f g).card = k) ≤
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ Finset.univ \ S, #(M i) := by
  let ℱ := (Fintype.piFinset M).filter fun g ↦ (agreeSet f g).card = k
  rw [Finset.card_eq_sum_card_fiberwise (f := agreeSet f)
    (t := (Finset.univ : Finset ι).powersetCard k)
    (fun g hg ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩)]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  let rest : (ι → V) → (↥(Finset.univ \ S) → V) := fun g i ↦ g i.1
  have hinj : Set.InjOn rest ↑(ℱ.filter fun g ↦ agreeSet f g = S) := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
    funext i; by_cases hiS : i ∈ S
    · exact (mem_agreeSet_iff.mp (hg₁.2.symm ▸ hiS : i ∈ agreeSet f g₁)).symm.trans
        (mem_agreeSet_iff.mp (hg₂.2.symm ▸ hiS : i ∈ agreeSet f g₂))
    · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩
  have hto : ∀ g ∈ ℱ.filter fun g ↦ agreeSet f g = S,
      rest g ∈ Fintype.piFinset (fun i : ↥(Finset.univ \ S) ↦ M i.1) := fun g hg ↦
    Fintype.mem_piFinset.mpr fun i ↦
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1 i.1
  have hle := Finset.card_le_card_of_injOn rest hto hinj
  rwa [Fintype.card_piFinset, Finset.prod_coe_sort (Finset.univ \ S) (fun i ↦ #(M i))] at hle

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]

/-- Selections from pairwise disjoint vertex subsets are injective. -/
lemma inj_of_mem_piFinset {ι V : Type*} [Fintype ι] [DecidableEq ι]
    {parts_sub M : ι → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (parts_sub i) (parts_sub j))
    (hsub : ∀ i, M i ⊆ parts_sub i) {f : ι → V} (hf : f ∈ Fintype.piFinset M) :
    Function.Injective f := fun i₁ i₂ heq ↦ by
  by_contra hne
  have h1 := hsub i₁ (Fintype.mem_piFinset.mp hf i₁)
  have h2 := hsub i₂ (Fintype.mem_piFinset.mp hf i₂)
  rw [← heq] at h2; exact Finset.disjoint_left.mp (hdisj hne) h1 h2

/-- For selections `f₁, f₂` from pairwise disjoint parts, the intersection of their images equals
the image of `agreeSet f₁ f₂` under `f₁`. -/
lemma image_inter_eq_agree_image {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    {parts_sub M : ι → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (parts_sub i) (parts_sub j))
    (hsub : ∀ i, M i ⊆ parts_sub i) {f₁ f₂ : ι → V}
    (hf₁ : f₁ ∈ Fintype.piFinset M) (hf₂ : f₂ ∈ Fintype.piFinset M) :
    (Finset.univ.image f₁) ∩ (Finset.univ.image f₂) = (agreeSet f₁ f₂).image f₁ := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, mem_agreeSet_iff]
  constructor
  · rintro ⟨⟨i₁, rfl⟩, ⟨i₂, hi₂⟩⟩
    have hieq : i₁ = i₂ := by
      by_contra hne
      have h1 := hsub i₁ (Fintype.mem_piFinset.mp hf₁ i₁)
      have h2 := hsub i₂ (Fintype.mem_piFinset.mp hf₂ i₂)
      rw [hi₂] at h2; exact Finset.disjoint_left.mp (hdisj hne) h1 h2
    subst hieq
    exact ⟨i₁, hi₂.symm, rfl⟩
  · rintro ⟨i, hfg, rfl⟩
    exact ⟨⟨i, rfl⟩, ⟨i, hfg.symm⟩⟩

/-- Bijection between non-diagonal edges `e ∈ E` with `e.toFinset ⊆ W` and a target family `T` of
`2`-element subsets. -/
lemma card_filter_toFinset_subset_bij {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (W : Finset V) (T : Finset (Finset V))
    (h1 : ∀ e ∈ E, e.toFinset ⊆ W → e.toFinset ∈ T)
    (h2 : ∀ t ∈ T, ∃ e ∈ E, e.toFinset = t ∧ e.toFinset ⊆ W) :
    #(Finset.univ.filter fun e : ↥E ↦ e.1.toFinset ⊆ W) = #T :=
  Finset.card_bij (fun e _ ↦ e.1.toFinset)
    (fun e he ↦ h1 e.1 e.2 (Finset.mem_filter.mp he).2)
    (fun e₁ _ e₂ _ heq ↦ Subtype.ext (sym2_eq_of_toFinset_eq (hE e₁.1 e₁.2) (hE e₂.1 e₂.2) heq))
    (fun t ht ↦ let ⟨e, heE, het, heW⟩ := h2 t ht
      ⟨⟨e, heE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heW⟩, het⟩)

/-- Subgraphs `G ≤ K` sharing the same edges on `Ev` are uniquely determined by their remaining
edges in `E'`. -/
lemma subgraph_toSub_injOn {V : Type*} [DecidableEq V]
    (K : SimpleGraph V) [Fintype K.edgeSet] (E' Ev : Finset (Sym2 V))
    (hpart : K.edgeFinset ⊆ Ev ∪ E')
    (ℱ : Finset (SimpleGraph V))
    (hle : ∀ G ∈ ℱ, G ≤ K)
    (hfib : ∀ G₁ ∈ ℱ, ∀ G₂ ∈ ℱ, ∀ e ∈ Ev, (e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet))
    (toSub : SimpleGraph V → Finset ↥E')
    (htoSub : ∀ G ∈ ℱ, ∀ e : ↥E', e ∈ toSub G ↔ e.1 ∈ G.edgeSet) :
    Set.InjOn toSub ↑ℱ := by
  intro G₁ hG₁ G₂ hG₂ heq
  rw [Finset.mem_coe] at hG₁ hG₂
  rw [← SimpleGraph.edgeSet_inj]; ext e
  have hedge : ∀ G ∈ ℱ, e ∈ G.edgeSet → e ∈ Ev ∨ e ∈ E' := fun G hG heG ↦
    Finset.mem_union.mp (hpart (K.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (hle G hG) heG)))
  by_cases hev : e ∈ Ev
  · exact hfib G₁ hG₁ G₂ hG₂ e hev
  · constructor <;> intro hmem
    · have heE' : e ∈ E' := (hedge G₁ hG₁ hmem).resolve_left hev
      have h1 : (⟨e, heE'⟩ : ↥E') ∈ toSub G₁ := (htoSub G₁ hG₁ ⟨e, heE'⟩).mpr hmem
      rw [heq] at h1
      exact (htoSub G₂ hG₂ ⟨e, heE'⟩).mp h1
    · have heE' : e ∈ E' := (hedge G₂ hG₂ hmem).resolve_left hev
      have h2 : (⟨e, heE'⟩ : ↥E') ∈ toSub G₂ := (htoSub G₂ hG₂ ⟨e, heE'⟩).mpr hmem
      rw [← heq] at h2
      exact (htoSub G₁ hG₁ ⟨e, heE'⟩).mp h2

/-- Converts an exponential Janson upper bound `exp (-t)` on subset-avoidance into the power-of-`2`
cardinality bound `2 ^ (|Ω| - t)`. -/
lemma card_le_two_rpow_of_janson {Ω α γ : Type*} [Fintype Ω] [DecidableEq Ω]
    (ℱ : Finset γ) (s : Finset α) (B : α → Finset Ω) (toSub : γ → Finset Ω)
    (hto : ∀ g ∈ ℱ, ∀ p ∈ s, ¬ B p ⊆ toSub g) (hinj : Set.InjOn toSub ↑ℱ)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hjanson : (#((Finset.univ : Finset (Finset Ω)).filter
        (fun R ↦ ∀ p ∈ s, ¬ B p ⊆ R)) : ℝ) / (2 ^ Fintype.card Ω : ℝ) ≤ Real.exp (-t)) :
    (ℱ.card : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card Ω : ℝ) - t) := by
  have hmaps : ∀ g ∈ ℱ,
      toSub g ∈ (Finset.univ : Finset (Finset Ω)).filter (fun R ↦ ∀ p ∈ s, ¬ B p ⊆ R) :=
    fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hto g hg⟩
  have hcard : (ℱ.card : ℝ) ≤
      (#((Finset.univ : Finset (Finset Ω)).filter (fun R ↦ ∀ p ∈ s, ¬ B p ⊆ R)) : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn toSub hmaps hinj
  have hpow := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ Fintype.card Ω : ℝ))).mp hjanson
  have hexp := exp_neg_le_two_rpow_neg ht0
  calc (ℱ.card : ℝ)
      ≤ Real.exp (-t) * (2 ^ Fintype.card Ω : ℝ) := hcard.trans hpow
    _ ≤ (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (Fintype.card Ω : ℝ) := by
        rw [← Real.rpow_natCast]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (2 : ℝ) ^ ((Fintype.card Ω : ℝ) - t) := by
        rw [mul_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]

/-- Zero-correlation (`Δ = 0`) Janson power-of-`2` cardinality bound. -/
lemma card_le_two_rpow_of_janson_zero {Ω α γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    (ℱ : Finset γ) (s : Finset α) (B : α → Finset Ω) (toSub : γ → Finset Ω)
    (hto : ∀ g ∈ ℱ, ∀ p ∈ s, ¬ B p ⊆ toSub g) (hinj : Set.InjOn toSub ↑ℱ)
    {μ Δ t : ℝ} (ht0 : 0 ≤ t)
    (hμ : μ = ∑ i ∈ s, (1 / 2 : ℝ) ^ #(B i))
    (hΔ : 2 * Δ = ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
      (1 / 2 : ℝ) ^ #(B i ∪ B j))
    (hΔ0 : Δ = 0) (ht_le : t ≤ μ / 2) :
    (ℱ.card : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card Ω : ℝ) - t) :=
  card_le_two_rpow_of_janson ℱ s B toSub hto hinj ht0
    ((finset_janson_card_div_pow_le_half_of_delta_eq_zero s B hμ hΔ hΔ0).trans
      (Real.exp_le_exp.mpr (by linarith)))

/-- Positive-correlation (`0 < Δ`) Janson power-of-`2` cardinality bound. -/
lemma card_le_two_rpow_of_janson_pos {Ω α γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    (ℱ : Finset γ) (s : Finset α) (B : α → Finset Ω) (toSub : γ → Finset Ω)
    (hto : ∀ g ∈ ℱ, ∀ p ∈ s, ¬ B p ⊆ toSub g) (hinj : Set.InjOn toSub ↑ℱ)
    {μ Δ t : ℝ} (ht0 : 0 ≤ t)
    (hμ : μ = ∑ i ∈ s, (1 / 2 : ℝ) ^ #(B i))
    (hΔ : 2 * Δ = ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
      (1 / 2 : ℝ) ^ #(B i ∪ B j))
    (hΔ_pos : 0 < Δ) (ht_le : t ≤ min (μ / 2) (μ ^ 2 / (4 * Δ))) :
    (ℱ.card : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card Ω : ℝ) - t) :=
  card_le_two_rpow_of_janson ℱ s B toSub hto hinj ht0
    ((finset_janson_card_div_pow_le s B hμ hΔ hΔ_pos).trans
      (Real.exp_le_exp.mpr (by linarith)))

/-- Lower bound on `min (μ / 2) (μ ^ 2 / (4 * Δ))` from `2 * Δ ≤ μ ^ 2 * A` and `a ≤ (2 * A)⁻¹`. -/
lemma janson_min_quad_bound {μ Δ a A : ℝ} (hΔ : 0 < Δ) (hA : 0 < A)
    (ha_lin : a ≤ μ / 2) (hΔ_le : 2 * Δ ≤ μ ^ 2 * A) (ha_quad : a ≤ (2 * A)⁻¹) :
    a ≤ min (μ / 2) (μ ^ 2 / (4 * Δ)) := by
  refine le_min ha_lin ?_
  have h1 : 2 * Δ * (1 / A) ≤ μ ^ 2 := by
    calc 2 * Δ * (1 / A) ≤ (μ ^ 2 * A) * (1 / A) :=
          mul_le_mul_of_nonneg_right hΔ_le (by positivity)
      _ = μ ^ 2 := by field_simp [hA.ne']
  have h2 : (2 * A)⁻¹ ≤ μ ^ 2 / (4 * Δ) := by
    rw [le_div_iff₀ (by positivity),
      show (2 * A)⁻¹ * (4 * Δ) = 2 * Δ * (1 / A) by field_simp [hA.ne']; ring]
    exact h1
  exact ha_quad.trans h2

end Helpers

/-! ### 3. Monochromatic Star Upper Bound (Lemma 6.8) -/

section LargeDegree

private def starB {n : ℕ} (parts : Finset (Finset (Fin n))) (v : Fin n)
    (f : {Q : Finset (Fin n) // Q ∈ parts} → Fin n) :
    Finset ↥((completePartiteGraph parts).edgeFinset.filter fun e ↦ v ∉ e) :=
  Finset.univ.filter fun e ↦ e.1.toFinset ⊆ Finset.univ.image f

private noncomputable def starMean {n : ℕ} (parts : Finset (Finset (Fin n))) (v : Fin n)
    (M_part : {Q : Finset (Fin n) // Q ∈ parts} → Finset (Fin n)) : ℝ :=
  ∑ f ∈ Fintype.piFinset M_part, (1 / 2 : ℝ) ^ #(starB parts v f)

private noncomputable def starDelta {n : ℕ} (parts : Finset (Finset (Fin n))) (v : Fin n)
    (M_part : {Q : Finset (Fin n) // Q ∈ parts} → Finset (Fin n)) : ℝ :=
  (∑ f ∈ Fintype.piFinset M_part,
    ∑ g ∈ (Fintype.piFinset M_part).filter
      (fun g ↦ g ≠ f ∧ ¬ Disjoint (starB parts v f) (starB parts v g)),
      (1 / 2 : ℝ) ^ #(starB parts v f ∪ starB parts v g)) / 2

private lemma largeDegree_edge_mem_E' {n : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {v : Fin n} {M_part : {Q : Finset (Fin n) // Q ∈ parts} → Finset (Fin n)}
    (hM_sub : ∀ Q, M_part Q ⊆ Q.1) (hM_not_v : ∀ Q, v ∉ M_part Q)
    {f : {Q : Finset (Fin n) // Q ∈ parts} → Fin n} (hf : f ∈ Fintype.piFinset M_part)
    {Q₁ Q₂ : {Q : Finset (Fin n) // Q ∈ parts}} (hQ : Q₁ ≠ Q₂) :
    s(f Q₁, f Q₂) ∈ (completePartiteGraph parts).edgeFinset.filter (fun e ↦ v ∉ e) := by
  have hadj := completePartiteGraph_adj_of_mem hparts_disj Q₁.2 Q₂.2
    (fun h ↦ hQ (Subtype.ext h)) (hM_sub Q₁ (Fintype.mem_piFinset.mp hf Q₁))
    (hM_sub Q₂ (Fintype.mem_piFinset.mp hf Q₂))
  refine Finset.mem_filter.mpr ⟨(completePartiteGraph parts).mem_edgeFinset.mpr hadj, ?_⟩
  rw [Sym2.mem_iff]; rintro (heq | heq)
  · exact hM_not_v Q₁ (heq ▸ Fintype.mem_piFinset.mp hf Q₁)
  · exact hM_not_v Q₂ (heq ▸ Fintype.mem_piFinset.mp hf Q₂)

private lemma largeDegree_B_inter {n : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id) {v : Fin n}
    {M_part : {Q : Finset (Fin n) // Q ∈ parts} → Finset (Fin n)}
    (hM_sub : ∀ Q, M_part Q ⊆ Q.1) (hM_not_v : ∀ Q, v ∉ M_part Q)
    {f g : {Q : Finset (Fin n) // Q ∈ parts} → Fin n}
    (hf : f ∈ Fintype.piFinset M_part) (hg : g ∈ Fintype.piFinset M_part) :
    #(starB parts v f ∩ starB parts v g) = (agreeSet f g).card.choose 2 := by
  have hdisj_sub : Pairwise fun Q₁ Q₂ : {Q : Finset (Fin n) // Q ∈ parts} ↦
      Disjoint Q₁.1 Q₂.1 := fun Q₁ Q₂ hne ↦ hparts_disj Q₁.2 Q₂.2 (fun h ↦ hne (Subtype.ext h))
  have hf_inj := inj_of_mem_piFinset hdisj_sub hM_sub hf
  have hsub_eq := image_inter_eq_agree_image hdisj_sub hM_sub hf hg
  have hfilter : starB parts v f ∩ starB parts v g =
      Finset.univ.filter (fun e ↦ e.1.toFinset ⊆ (agreeSet f g).image f) := by
    ext e; simp only [starB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      ← hsub_eq, Finset.subset_inter_iff]
  rw [hfilter, card_filter_toFinset_subset_bij _ (fun _ he ↦
      (completePartiteGraph parts).not_isDiag_of_mem_edgeFinset (Finset.mem_filter.mp he).1)
      ((agreeSet f g).image f) (((agreeSet f g).image f).powersetCard 2)
      (fun e he hsub ↦ Finset.mem_powersetCard.mpr ⟨hsub,
        Sym2.card_toFinset_of_not_isDiag e
          ((completePartiteGraph parts).not_isDiag_of_mem_edgeFinset (Finset.mem_filter.mp he).1)⟩)
      (fun t ht ↦ by
        rw [Finset.mem_powersetCard] at ht
        obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp ht.2
        obtain ⟨Q₁, _, hu⟩ := Finset.mem_image.mp (ht.1 (Finset.mem_insert_self u {w}))
        obtain ⟨Q₂, _, hw⟩ :=
          Finset.mem_image.mp (ht.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
        subst hu; subst hw
        exact ⟨s(f Q₁, f Q₂), largeDegree_edge_mem_E' hparts_disj hM_sub hM_not_v hf
          (fun h ↦ huw (congrArg f h)), Sym2.toFinset_mk_eq,
          by simpa [Sym2.toFinset_mk_eq] using ht.1⟩),
    Finset.card_powersetCard, Finset.card_image_of_injective _ hf_inj]

private lemma largeDegree_B_card {n r : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id) {v : Fin n}
    {M_part : {Q : Finset (Fin n) // Q ∈ parts} → Finset (Fin n)}
    (hM_sub : ∀ Q, M_part Q ⊆ Q.1) (hM_not_v : ∀ Q, v ∉ M_part Q)
    {f : {Q : Finset (Fin n) // Q ∈ parts} → Fin n} (hf : f ∈ Fintype.piFinset M_part) :
    #(starB parts v f) = r.choose 2 := by
  have h := largeDegree_B_inter hparts_disj hM_sub hM_not_v hf hf
  rw [Finset.inter_self] at h
  simpa [agreeSet_self, Finset.card_univ, Fintype.card_coe, hparts_card] using h

private lemma largeDegree_mu_eq {n r D : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id) {v : Fin n}
    {M_part : {Q : Finset (Fin n) // Q ∈ parts} → Finset (Fin n)}
    (hM_sub : ∀ Q, M_part Q ⊆ Q.1) (hM_card : ∀ Q, (M_part Q).card = D)
    (hM_not_v : ∀ Q, v ∉ M_part Q) :
    starMean parts v M_part = (D : ℝ) ^ r * (1 / 2 : ℝ) ^ (r.choose 2) := by
  have h𝒦_card : (Fintype.piFinset M_part).card = D ^ r := by
    rw [Fintype.card_piFinset, Finset.prod_congr rfl (fun Q _ ↦ hM_card Q), Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, hparts_card]
  dsimp only [starMean]
  rw [Finset.sum_congr rfl (fun f hf ↦ by
      rw [largeDegree_B_card hparts_card hparts_disj hM_sub hM_not_v hf]),
    Finset.sum_const, h𝒦_card, nsmul_eq_mul, Nat.cast_pow]

private lemma largeDegree_mu_half_ge {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ^ r * r ≤ D) :
    (D : ℝ) ^ 2 / 4 ≤ (D : ℝ) ^ r * (1 / 2 : ℝ) ^ (r.choose 2) / 2 := by
  have hmono := nat_le_of_step_le (g := fun ℓ ↦ (D : ℝ) ^ ℓ * (1 / 2 : ℝ) ^ (ℓ.choose 2)) hr
    fun k _ hkr ↦ by
      have h1 : 2 ^ k ≤ D := ((Nat.pow_le_pow_right (by norm_num) hkr.le).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < r))).trans hD
      have hfac : 1 ≤ (D : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact_mod_cast h1
      calc (D : ℝ) ^ k * (1 / 2 : ℝ) ^ (k.choose 2)
          ≤ ((D : ℝ) ^ k * (1 / 2 : ℝ) ^ (k.choose 2)) * ((D : ℝ) * (1 / 2 : ℝ) ^ k) :=
            le_mul_of_one_le_right (by positivity) hfac
        _ = (D : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ ((k + 1).choose 2) := by
            rw [choose_two_succ k, pow_add, pow_succ]; ring
  rw [show (D : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 : ℕ).choose 2 = (D : ℝ) ^ 2 / 2 by norm_num; ring]
    at hmono
  linarith

private lemma largeDegree_delta_pos {n r D : ℕ} (hr : 3 ≤ r) (hD : 2 ^ r * r ≤ D)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id) {v : Fin n}
    {M_part : {Q : Finset (Fin n) // Q ∈ parts} → Finset (Fin n)}
    (hM_sub : ∀ Q, M_part Q ⊆ Q.1) (hM_card : ∀ Q, (M_part Q).card = D)
    (hM_not_v : ∀ Q, v ∉ M_part Q) :
    0 < starDelta parts v M_part := by
  dsimp only [starDelta]
  let 𝒦 := Fintype.piFinset M_part
  have hD_pos : 0 < D := (Nat.mul_pos (by positivity) (by omega)).trans_le hD
  have hD2 : 2 ≤ D := (show 2 ≤ 2 ^ 3 * 3 by norm_num).trans
    ((Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hr) hr).trans hD)
  obtain ⟨f₀, hf₀⟩ : 𝒦.Nonempty := by
    rw [← Finset.card_pos, Fintype.card_piFinset]
    exact Finset.prod_pos fun Q _ ↦ by rw [hM_card Q]; exact hD_pos
  obtain ⟨Q₀, _⟩ : (Finset.univ : Finset {Q : Finset (Fin n) // Q ∈ parts}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_coe, hparts_card]; omega
  obtain ⟨y, hyM, hy_ne⟩ := Finset.exists_mem_ne
    (by rw [hM_card Q₀]; omega : 1 < (M_part Q₀).card) (f₀ Q₀)
  let g₀ := Function.update f₀ Q₀ y
  have hg₀_mem : g₀ ∈ 𝒦 := Fintype.mem_piFinset.mpr fun Q ↦ by
    by_cases hQQ : Q = Q₀
    · subst hQQ; simpa [g₀] using hyM
    · simp [g₀, hQQ, Fintype.mem_piFinset.mp hf₀ Q]
  have hagree_g₀ : agreeSet f₀ g₀ = Finset.univ.erase Q₀ := by
    ext Q; simp only [mem_agreeSet_iff, g₀, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hQQ : Q = Q₀
    · subst hQQ; simp [hy_ne.symm]
    · simp [hQQ]
  have hdisj_g₀ : ¬ Disjoint (starB parts v f₀) (starB parts v g₀) := by
    rw [Finset.not_disjoint_iff_nonempty_inter, ← Finset.card_pos,
      largeDegree_B_inter hparts_disj hM_sub hM_not_v hf₀ hg₀_mem, hagree_g₀,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe,
      hparts_card]
    exact Nat.choose_pos (by omega)
  have hsingle : (1 / 2 : ℝ) ^ #(starB parts v f₀ ∪ starB parts v g₀) ≤
      ∑ g ∈ 𝒦.filter (fun g ↦ g ≠ f₀ ∧ ¬ Disjoint (starB parts v f₀) (starB parts v g)),
        (1 / 2 : ℝ) ^ #(starB parts v f₀ ∪ starB parts v g) :=
    Finset.single_le_sum
      (f := fun g ↦ (1 / 2 : ℝ) ^ #(starB parts v f₀ ∪ starB parts v g))
      (fun _ _ ↦ by positivity)
      (Finset.mem_filter.mpr
        ⟨hg₀_mem, fun h ↦ hy_ne (by simpa [g₀] using congrFun h Q₀), hdisj_g₀⟩)
  have hdouble : ∑ g ∈ 𝒦.filter
          (fun g ↦ g ≠ f₀ ∧ ¬ Disjoint (starB parts v f₀) (starB parts v g)),
          (1 / 2 : ℝ) ^ #(starB parts v f₀ ∪ starB parts v g) ≤
      ∑ f ∈ 𝒦, ∑ g ∈ 𝒦.filter (fun g ↦ g ≠ f ∧ ¬ Disjoint (starB parts v f) (starB parts v g)),
        (1 / 2 : ℝ) ^ #(starB parts v f ∪ starB parts v g) :=
    Finset.single_le_sum
      (f := fun f ↦ ∑ g ∈ 𝒦.filter
        (fun g ↦ g ≠ f ∧ ¬ Disjoint (starB parts v f) (starB parts v g)),
        (1 / 2 : ℝ) ^ #(starB parts v f ∪ starB parts v g))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hf₀
  have hterm_pos : 0 < (1 / 2 : ℝ) ^ #(starB parts v f₀ ∪ starB parts v g₀) := by positivity
  linarith

private lemma largeDegree_delta_le {n r D : ℕ} (hr : 3 ≤ r) (hD : 2 ^ r * r ≤ D)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id) {v : Fin n}
    {M_part : {Q : Finset (Fin n) // Q ∈ parts} → Finset (Fin n)}
    (hM_sub : ∀ Q, M_part Q ⊆ Q.1) (hM_card : ∀ Q, (M_part Q).card = D)
    (hM_not_v : ∀ Q, v ∉ M_part Q) :
    2 * starDelta parts v M_part ≤
      (starMean parts v M_part) ^ 2 * (4 * (r : ℝ) ^ 2 / (D : ℝ) ^ 2) := by
  let PartSub := {Q : Finset (Fin n) // Q ∈ parts}
  let 𝒦 := Fintype.piFinset M_part
  let μ := starMean parts v M_part
  have hD_pos : 0 < D := (Nat.mul_pos (by positivity) (by omega)).trans_le hD
  have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have h𝒦_card : 𝒦.card = D ^ r := by
    rw [Fintype.card_piFinset, Finset.prod_congr rfl (fun Q _ ↦ hM_card Q), Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, hparts_card]
  have hB_card : ∀ f ∈ 𝒦, #(starB parts v f) = r.choose 2 := fun f hf ↦
    largeDegree_B_card hparts_card hparts_disj hM_sub hM_not_v hf
  have hμ_eq : μ = (D : ℝ) ^ r * (1 / 2 : ℝ) ^ (r.choose 2) :=
    largeDegree_mu_eq hparts_card hparts_disj hM_sub hM_card hM_not_v
  let S_k : ℝ := ∑ k ∈ Finset.Icc 2 (r - 1),
    (2 : ℝ) ^ (k.choose 2) * (r : ℝ) ^ k / (D : ℝ) ^ k
  have hfiber_f : ∀ f ∈ 𝒦,
      (∑ g ∈ 𝒦.filter (fun g ↦ g ≠ f ∧ ¬ Disjoint (starB parts v f) (starB parts v g)),
        (1 / 2 : ℝ) ^ #(starB parts v f ∪ starB parts v g)) ≤
        μ * (1 / 2 : ℝ) ^ (r.choose 2) * S_k := fun f hf ↦ by
    let ℱ_f := 𝒦.filter fun g ↦ g ≠ f ∧ ¬ Disjoint (starB parts v f) (starB parts v g)
    have hmaps_k : ∀ g ∈ ℱ_f, (agreeSet f g).card ∈ Finset.Icc 2 (r - 1) := fun g hg ↦ by
      have hgm := Finset.mem_filter.mp hg
      have hpos : 0 < #(starB parts v f ∩ starB parts v g) := by
        rw [Finset.card_pos, ← Finset.not_disjoint_iff_nonempty_inter]; exact hgm.2.2
      rw [largeDegree_B_inter hparts_disj hM_sub hM_not_v hf hgm.1] at hpos
      have h2 : 2 ≤ (agreeSet f g).card := by
        by_contra hlt; push Not at hlt; rw [Nat.choose_eq_zero_of_lt hlt] at hpos; omega
      have hlt : (agreeSet f g).card < r := by
        by_contra hge
        have hle := Finset.card_le_univ (agreeSet f g); rw [Fintype.card_coe, hparts_card] at hle
        exact hgm.2.1
          (agreeSet_eq_univ_of_card_eq (f := f) (g := g)
            (by rw [Fintype.card_coe, hparts_card]; omega)).symm
      exact Finset.mem_Icc.mpr ⟨h2, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_k, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hcongr : (∑ g ∈ ℱ_f.filter (fun g ↦ (agreeSet f g).card = k),
          (1 / 2 : ℝ) ^ #(starB parts v f ∪ starB parts v g)) =
        ∑ _ ∈ ℱ_f.filter (fun g ↦ (agreeSet f g).card = k),
          (1 / 2 : ℝ) ^ (2 * r.choose 2 - k.choose 2) := Finset.sum_congr rfl fun g hg ↦ by
      have hgm := Finset.mem_filter.mp hg
      have hg_in := (Finset.mem_filter.mp hgm.1).1
      have hu := Finset.card_union_add_card_inter (starB parts v f) (starB parts v g)
      rw [hB_card f hf, hB_card g hg_in,
        largeDegree_B_inter hparts_disj hM_sub hM_not_v hf hg_in, hgm.2] at hu
      congr 1; omega
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcnt : #(ℱ_f.filter fun g ↦ (agreeSet f g).card = k) ≤ r.choose k * D ^ (r - k) := by
      refine (Finset.card_le_card fun g hg ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1,
          (Finset.mem_filter.mp hg).2⟩).trans ((card_filter_agree_eq_le M_part f k).trans ?_)
      have hprod : ∀ S ∈ (Finset.univ : Finset PartSub).powersetCard k,
          (∏ i ∈ Finset.univ \ S, #(M_part i)) = D ^ (r - k) := fun S hS ↦ by
        rw [Finset.mem_powersetCard] at hS
        rw [Finset.prod_congr rfl (fun i _ ↦ hM_card i), Finset.prod_const,
          Finset.card_sdiff_of_subset hS.1, Finset.card_univ, Fintype.card_coe, hparts_card, hS.2]
      rw [Finset.sum_congr rfl hprod, Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hparts_card]
    have hpow_eq : (1 / 2 : ℝ) ^ (2 * r.choose 2 - k.choose 2) =
        ((1 / 2 : ℝ) ^ (r.choose 2)) ^ 2 * (2 : ℝ) ^ (k.choose 2) := by
      rw [half_pow_sub (by have := Nat.choose_le_choose 2 (by omega : k ≤ r); omega),
        pow_mul, ← pow_mul]; ring_nf
    have hcnt_r : (#(ℱ_f.filter fun g ↦ (agreeSet f g).card = k) : ℝ) ≤
        (r : ℝ) ^ k * (D : ℝ) ^ (r - k) :=
      (Nat.cast_le.mpr hcnt).trans (by
        rw [Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow r k) (by positivity))
    have hDrk : (D : ℝ) ^ (r - k) * (D : ℝ) ^ k = (D : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc (#(ℱ_f.filter fun g ↦ (agreeSet f g).card = k) : ℝ) *
          (1 / 2 : ℝ) ^ (2 * r.choose 2 - k.choose 2)
        ≤ ((r : ℝ) ^ k * (D : ℝ) ^ (r - k)) *
            (((1 / 2 : ℝ) ^ (r.choose 2)) ^ 2 * (2 : ℝ) ^ (k.choose 2)) := by
          rw [← hpow_eq]; exact mul_le_mul_of_nonneg_right hcnt_r (by positivity)
      _ = μ * (1 / 2 : ℝ) ^ (r.choose 2) *
            ((2 : ℝ) ^ (k.choose 2) * (r : ℝ) ^ k / (D : ℝ) ^ k) := by
          rw [hμ_eq]
          field_simp [show (D : ℝ) ^ k ≠ 0 by positivity]
          exact hDrk
  have hS_k_le : S_k ≤ 4 * (r : ℝ) ^ 2 / (D : ℝ) ^ 2 := by
    let fk : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k.choose 2) * (r : ℝ) ^ k / (D : ℝ) ^ k
    have hfk_step : ∀ k, 2 ≤ k → k < r - 1 → fk (k + 1) ≤ (1 / 2 : ℝ) * fk k :=
        fun k _ hk_lt ↦ by
      have hrat : (2 : ℝ) ^ k * (r : ℝ) / (D : ℝ) ≤ 1 / 2 := by
        have hcast : (2 : ℝ) ^ (k + 1) * (r : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast
            (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hD
        rw [pow_succ] at hcast; rw [div_le_iff₀ hD_rpos]; linarith
      dsimp only [fk]; rw [choose_two_succ k, pow_add, pow_succ (r : ℝ), pow_succ (D : ℝ)]
      have heq : (2 : ℝ) ^ (k.choose 2) * (2 : ℝ) ^ k * ((r : ℝ) ^ k * (r : ℝ)) /
            ((D : ℝ) ^ k * (D : ℝ)) =
          ((2 : ℝ) ^ k * (r : ℝ) / (D : ℝ)) *
            ((2 : ℝ) ^ (k.choose 2) * (r : ℝ) ^ k / (D : ℝ) ^ k) := by
        field_simp [show (D : ℝ) ^ k ≠ 0 by positivity, hD_rpos.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_right hrat (by positivity)
    exact (sum_Icc_le_two_mul_of_ratio_half (by positivity : 0 ≤ fk 2) hfk_step).trans_eq
      (by dsimp only [fk]; norm_num; ring)
  calc 2 * starDelta parts v M_part
      = ∑ f ∈ 𝒦,
          ∑ g ∈ 𝒦.filter (fun g ↦ g ≠ f ∧ ¬ Disjoint (starB parts v f) (starB parts v g)),
            (1 / 2 : ℝ) ^ #(starB parts v f ∪ starB parts v g) :=
        mul_div_cancel₀ _ two_ne_zero
    _ ≤ ∑ _ ∈ 𝒦, μ * (1 / 2 : ℝ) ^ (r.choose 2) * S_k := Finset.sum_le_sum hfiber_f
    _ = μ ^ 2 * S_k := by
        rw [Finset.sum_const, h𝒦_card, nsmul_eq_mul, Nat.cast_pow, hμ_eq]; ring
    _ ≤ μ ^ 2 * (4 * (r : ℝ) ^ 2 / (D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hS_k_le (sq_nonneg μ)

private lemma largeDegree_fiber_le {n r D : ℕ} (hr : 2 ≤ r) (hD : 2 ^ r * r ≤ D)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {P : Finset (Fin n)} (hP : P ∈ parts) {v : Fin n} (hv : v ∈ P)
    {L : Finset (Fin n)} (hLP : L ⊆ P.erase v) (hL_card : L.card = D)
    {S : SimpleGraph (Fin n)} (hS : ∀ x y, S.Adj x y ↔ (x = v ∧ y ∈ L) ∨ (y = v ∧ x ∈ L))
    (Rv : Finset (Sym2 (Fin n))) :
    ((by classical exact
        #((krFreeStarGraphs r D parts P v S).filter
            fun G ↦ G.edgeFinset ∩
              ((completePartiteGraph parts).edgeFinset.filter fun e ↦ v ∈ e) = Rv) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((((completePartiteGraph parts).edgeFinset.filter fun e ↦ v ∉ e).card : ℝ) -
        (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) := by
  classical
  let K := completePartiteGraph parts
  let Ev := K.edgeFinset.filter fun e ↦ v ∈ e
  let E' := K.edgeFinset.filter fun e ↦ v ∉ e
  let 𝒢_R := (krFreeStarGraphs r D parts P v S).filter fun G ↦ G.edgeFinset ∩ Ev = Rv
  have hcard_eq : (by classical exact
      #((krFreeStarGraphs r D parts P v S).filter
          fun G ↦ G.edgeFinset ∩
            ((completePartiteGraph parts).edgeFinset.filter fun e ↦ v ∈ e) = Rv)) = 𝒢_R.card := by
    convert rfl
  rw [hcard_eq]
  rcases 𝒢_R.eq_empty_or_nonempty with hemp | ⟨G₀, hG₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have hadj_iff_Rv : ∀ G ∈ 𝒢_R, ∀ u : Fin n, G.Adj v u ↔ s(v, u) ∈ Rv := fun G hG u ↦ by
    have hGm := Finset.mem_filter.mp hG
    rw [← hGm.2]
    exact ⟨fun hadj ↦ Finset.mem_inter.mpr ⟨G.mem_edgeFinset.mpr hadj,
        Finset.mem_filter.mpr ⟨K.mem_edgeFinset.mpr
          (((mem_krFreeStarGraphs_iff G).mp hGm.1).1 hadj), Sym2.mem_mk_left v u⟩⟩,
      fun hmem ↦ G.mem_edgeFinset.mp (Finset.mem_inter.mp hmem).1⟩
  have hN_ex : ∀ Q ∈ parts.erase P, ∃ N ⊆ Q.filter (fun u ↦ s(v, u) ∈ Rv), N.card = D :=
    fun Q hQ ↦ Finset.exists_subset_card_eq (by
      have heq : Q.filter (G₀.Adj v) = Q.filter (fun u ↦ s(v, u) ∈ Rv) := by
        ext u; simp only [Finset.mem_filter]; rw [hadj_iff_Rv G₀ hG₀ u]
      rw [← heq]; exact ((mem_krFreeStarGraphs_iff G₀).mp (Finset.mem_filter.mp hG₀).1).2.2 Q hQ)
  let N_Q : Finset (Fin n) → Finset (Fin n) := fun Q ↦
    if hQ : Q ∈ parts.erase P then (hN_ex Q hQ).choose else ∅
  let PartSub := {Q : Finset (Fin n) // Q ∈ parts}
  let M_part : PartSub → Finset (Fin n) := fun Q ↦ if Q.1 = P then L else N_Q Q.1
  have hM_sub : ∀ Q, M_part Q ⊆ Q.1 := fun Q ↦ by
    dsimp only [M_part]; split_ifs with hQP
    · exact hQP ▸ hLP.trans (Finset.erase_subset _ _)
    · have hQer := Finset.mem_erase.mpr ⟨hQP, Q.2⟩
      simp only [N_Q, hQer, ↓reduceDIte]
      exact (hN_ex Q.1 hQer).choose_spec.1.trans (Finset.filter_subset _ _)
  have hM_card : ∀ Q, (M_part Q).card = D := fun Q ↦ by
    dsimp only [M_part]; split_ifs with hQP
    · exact hL_card
    · have hQer := Finset.mem_erase.mpr ⟨hQP, Q.2⟩
      simp only [N_Q, hQer, ↓reduceDIte]
      exact (hN_ex Q.1 hQer).choose_spec.2
  have hM_not_v : ∀ Q, v ∉ M_part Q := fun Q hvM ↦ by
    dsimp only [M_part] at hvM; split_ifs at hvM with hQP
    · exact Finset.notMem_erase v P (hLP hvM)
    · have hQer := Finset.mem_erase.mpr ⟨hQP, Q.2⟩
      simp only [N_Q, hQer, ↓reduceDIte] at hvM
      have hvQ := (Finset.mem_filter.mp ((hN_ex Q.1 hQer).choose_spec.1 hvM)).1
      exact Finset.disjoint_left.mp (hparts_disj hP Q.2 (Ne.symm hQP)) hv hvQ
  have hM_adj : ∀ G ∈ 𝒢_R, ∀ Q : PartSub, ∀ u ∈ M_part Q, (G ⊔ S).Adj v u :=
      fun G hG Q u hu ↦ by
    dsimp only [M_part] at hu; split_ifs at hu with hQP
    · right; exact (hS v u).mpr (Or.inl ⟨rfl, hu⟩)
    · have hQer := Finset.mem_erase.mpr ⟨hQP, Q.2⟩
      simp only [N_Q, hQer, ↓reduceDIte] at hu
      left
      exact (hadj_iff_Rv G hG u).mpr
        (Finset.mem_filter.mp ((hN_ex Q.1 hQer).choose_spec.1 hu)).2
  let Ω := ↥E'
  let 𝒦 := Fintype.piFinset M_part
  let B := starB parts v
  let toSub : SimpleGraph (Fin n) → Finset Ω := fun G ↦
    Finset.univ.filter fun e : Ω ↦ e.1 ∈ G.edgeSet
  have hdisj_sub : Pairwise fun Q₁ Q₂ : PartSub ↦ Disjoint Q₁.1 Q₂.1 :=
    fun Q₁ Q₂ hne ↦ hparts_disj Q₁.2 Q₂.2 (fun h ↦ hne (Subtype.ext h))
  have hto_avoid : ∀ G ∈ 𝒢_R, ∀ f ∈ 𝒦, ¬ B f ⊆ toSub G := fun G hG f hf hBR ↦ by
    have hv_not : v ∉ Finset.univ.image f := by
      rw [Finset.mem_image]; rintro ⟨Q, _, rfl⟩; exact hM_not_v Q (Fintype.mem_piFinset.mp hf Q)
    have hT_card : (insert v (Finset.univ.image f)).card = r + 1 := by
      rw [Finset.card_insert_of_notMem hv_not,
        Finset.card_image_of_injective _ (inj_of_mem_piFinset hdisj_sub hM_sub hf),
        Finset.card_univ, Fintype.card_coe, hparts_card, add_comm]
    refine ((mem_krFreeStarGraphs_iff G).mp (Finset.mem_filter.mp hG).1).2.1
      (insert v (Finset.univ.image f)) ⟨fun x hx y hy hxy ↦ ?_, hT_card⟩
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hx hy
    rcases hx with rfl | ⟨Q₁, rfl⟩ <;> rcases hy with rfl | ⟨Q₂, rfl⟩
    · exact absurd rfl hxy
    · exact hM_adj G hG Q₂ (f Q₂) (Fintype.mem_piFinset.mp hf Q₂)
    · exact (hM_adj G hG Q₁ (f Q₁) (Fintype.mem_piFinset.mp hf Q₁)).symm
    · have heB : (⟨s(f Q₁, f Q₂), largeDegree_edge_mem_E' hparts_disj hM_sub hM_not_v hf
          (fun h ↦ hxy (congrArg f h))⟩ : Ω) ∈ B f := by
        dsimp only [B, starB]
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [Sym2.toFinset_mk_eq]; intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem f (Finset.mem_univ _)
      left; exact (Finset.mem_filter.mp (hBR heB)).2
  have hto_inj := subgraph_toSub_injOn K E' Ev
    (fun e he ↦ by simp only [Ev, E', Finset.mem_union, Finset.mem_filter]; tauto) 𝒢_R
    (fun G hG ↦ ((mem_krFreeStarGraphs_iff G).mp (Finset.mem_filter.mp hG).1).1)
    (fun G₁ hG₁ G₂ hG₂ e he ↦ by
      have hiff : ∀ G ∈ 𝒢_R, e ∈ G.edgeSet ↔ e ∈ Rv := fun G hG ↦ by
        rw [← G.mem_edgeFinset, ← (Finset.mem_filter.mp hG).2]
        exact ⟨fun h ↦ Finset.mem_inter.mpr ⟨h, he⟩, fun h ↦ (Finset.mem_inter.mp h).1⟩
      rw [hiff G₁ hG₁, hiff G₂ hG₂])
    toSub
    (fun _ _ e ↦ by simp [toSub])
  let μ : ℝ := starMean parts v M_part
  let Δ : ℝ := starDelta parts v M_part
  have hμ_eq : μ = (D : ℝ) ^ r * (1 / 2 : ℝ) ^ (r.choose 2) :=
    largeDegree_mu_eq hparts_card hparts_disj hM_sub hM_card hM_not_v
  have hD_pos : 0 < D := (Nat.mul_pos (by positivity) (by omega)).trans_le hD
  have hlin : (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) ≤ μ / 2 := by
    have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : (0 : ℝ) < 4)
      (by nlinarith)).trans ?_
    exact (largeDegree_mu_half_ge hr hD).trans_eq (by rw [hμ_eq])
  have h2Δ : 2 * Δ = ∑ f ∈ 𝒦,
      ∑ g ∈ 𝒦.filter (fun g ↦ g ≠ f ∧ ¬ Disjoint (B f) (B g)),
        (1 / 2 : ℝ) ^ #(B f ∪ B g) := by
    dsimp only [Δ, starDelta]
    exact mul_div_cancel₀ _ two_ne_zero
  have hres : (𝒢_R.card : ℝ) ≤
      (2 : ℝ) ^ ((Fintype.card Ω : ℝ) - (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) := by
    rcases eq_or_lt_of_le hr with rfl | hr3
    · have hΔ0 : Δ = 0 := by
        have hzero : ∀ f ∈ 𝒦, ∀ g ∈ 𝒦.filter (fun g ↦ g ≠ f ∧ ¬ Disjoint (B f) (B g)),
            False := fun f hf g hg ↦ by
          have hgm := Finset.mem_filter.mp hg
          have hpos : 0 < #(B f ∩ B g) := by
            rw [Finset.card_pos, ← Finset.not_disjoint_iff_nonempty_inter]; exact hgm.2.2
          rw [largeDegree_B_inter hparts_disj hM_sub hM_not_v hf hgm.1] at hpos
          have h2 : 2 ≤ (agreeSet f g).card := by
            by_contra hlt; push Not at hlt; rw [Nat.choose_eq_zero_of_lt hlt] at hpos; omega
          have hle := Finset.card_le_univ (agreeSet f g)
          rw [Fintype.card_coe, hparts_card] at hle
          exact hgm.2.1
            (agreeSet_eq_univ_of_card_eq (f := f) (g := g)
              (by rw [Fintype.card_coe, hparts_card]; omega)).symm
        have h2Δ0 : 2 * Δ = 0 := by
          rw [h2Δ]
          exact Finset.sum_eq_zero fun f hf ↦ Finset.sum_eq_zero fun g hg ↦ (hzero f hf g hg).elim
        linarith
      exact card_le_two_rpow_of_janson_zero 𝒢_R 𝒦 B toSub hto_avoid hto_inj
        (by positivity) (rfl : μ = _) h2Δ hΔ0 hlin
    · have hΔ_pos : 0 < Δ :=
        largeDegree_delta_pos hr3 hD hparts_card hparts_disj hM_sub hM_card hM_not_v
      have hΔ_bound : 2 * Δ ≤ μ ^ 2 * (4 * (r : ℝ) ^ 2 / (D : ℝ) ^ 2) :=
        largeDegree_delta_le hr3 hD hparts_card hparts_disj hM_sub hM_card hM_not_v
      have hquad := janson_min_quad_bound hΔ_pos (by positivity : 0 < 4 * (r : ℝ) ^ 2 / (D : ℝ) ^ 2)
        hlin hΔ_bound (by
          rw [show (2 * (4 * (r : ℝ) ^ 2 / (D : ℝ) ^ 2))⁻¹ = (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2) by
            field_simp [show (D : ℝ) ≠ 0 by positivity, show (r : ℝ) ≠ 0 by positivity]; ring])
      exact card_le_two_rpow_of_janson_pos 𝒢_R 𝒦 B toSub hto_avoid hto_inj
        (by positivity) (rfl : μ = _) h2Δ hΔ_pos hquad
  rwa [Fintype.card_coe E'] at hres

/-- **Monochromatic star upper bound** (Lemma 6.8): for `D ≥ 2 ^ r * r`,
a pairwise disjoint family `parts` of `r` subsets of `Fin n`, `P ∈ parts`, `v ∈ P`, `L ⊆ P.erase v`
with `L.card = D`, and a star `S = K_{1, D}` centered at `v` with leaf set `L`, at most
`2 ^ (e(K_parts) - D^2 / (8 * r^2))` subgraphs `G ≤ K_parts` make `G ⊔ S` `K_{r+1}`-free while
having `deg_G(v, Q) ≥ D` for all `Q ∈ parts \ {P}`. -/
theorem lemma_Kr_free_large_degree {n r D : ℕ} (hD : 2 ^ r * r ≤ D)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {P : Finset (Fin n)} (hP : P ∈ parts) {v : Fin n} (hv : v ∈ P)
    {L : Finset (Fin n)} (hLP : L ⊆ P.erase v) (hL_card : L.card = D)
    {S : SimpleGraph (Fin n)} (hS : ∀ x y, S.Adj x y ↔ (x = v ∧ y ∈ L) ∨ (y = v ∧ x ∈ L)) :
    ((krFreeStarGraphs r D parts P v S).card : ℝ) ≤
      (2 : ℝ) ^ (((completePartiteGraph parts).edgeFinset.card : ℝ) -
        (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) := by
  classical
  have hr : 1 ≤ r := by
    rw [← hparts_card]
    exact Finset.card_pos.mpr ⟨P, hP⟩
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hD2 : 2 ≤ D := by simpa using hD
    obtain ⟨w, hwL⟩ := Finset.card_pos.mp (by rw [hL_card]; omega : 0 < L.card)
    have hw_ne : w ≠ v := (Finset.mem_erase.mp (hLP hwL)).1
    have hemp : krFreeStarGraphs 1 D parts P v S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro G hG
      refine ((mem_krFreeStarGraphs_iff G).mp hG).2.1 {v, w}
        ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair hw_ne.symm⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
      · exact absurd rfl hxy
      · exact Or.inr ((hS v w).mpr (Or.inl ⟨rfl, hwL⟩))
      · exact Or.inr ((hS w v).mpr (Or.inr ⟨rfl, hwL⟩))
      · exact absurd rfl hxy
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  · let K := completePartiteGraph parts
    let Ev := K.edgeFinset.filter fun e ↦ v ∈ e
    let E' := K.edgeFinset.filter fun e ↦ v ∉ e
    let 𝒢 := krFreeStarGraphs r D parts P v S
    rw [show krFreeStarGraphs r D parts P v S = 𝒢 from rfl,
      Finset.card_eq_sum_card_fiberwise
        (f := fun G : SimpleGraph (Fin n) ↦ G.edgeFinset ∩ Ev)
        (t := Ev.powerset)
        (fun _ _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right),
      Nat.cast_sum]
    have hfib_le : ∀ Rv ∈ Ev.powerset,
        ((𝒢.filter fun G ↦ G.edgeFinset ∩ Ev = Rv).card : ℝ) ≤
          (2 : ℝ) ^ ((E'.card : ℝ) - (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) := fun Rv _ ↦ by
      convert largeDegree_fiber_le hr2 hD hparts_card hparts_disj hP hv hLP hL_card hS Rv using 2
    refine (Finset.sum_le_sum hfib_le).trans ?_
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hdisj : Disjoint Ev E' := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : Ev ∪ E' = K.edgeFinset := by
      ext e; simp only [Ev, E', Finset.mem_union, Finset.mem_filter]; tauto
    have hcast : (Ev.card : ℝ) + (E'.card : ℝ) = (K.edgeFinset.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion])
    exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by linarith))

/-- Specialization of `lemma_Kr_free_large_degree` to the canonical star carrier
`starGraphOn v L`. -/
theorem lemma_Kr_free_large_degree_starGraphOn {n r D : ℕ} (hD : 2 ^ r * r ≤ D)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {P : Finset (Fin n)} (hP : P ∈ parts) {v : Fin n} (hv : v ∈ P)
    {L : Finset (Fin n)} (hLP : L ⊆ P.erase v) (hL_card : L.card = D) :
    ((krFreeStarGraphs r D parts P v (starGraphOn v L)).card : ℝ) ≤
      (2 : ℝ) ^ (((completePartiteGraph parts).edgeFinset.card : ℝ) -
        (D : ℝ) ^ 2 / (8 * (r : ℝ) ^ 2)) :=
  lemma_Kr_free_large_degree hD hparts_card hparts_disj hP hv hLP hL_card
    (starGraphOn_adj_of_notMem fun hvL ↦ (Finset.mem_erase.mp (hLP hvL)).1 rfl)

end LargeDegree

end Papers.arxiv_1910_09208
