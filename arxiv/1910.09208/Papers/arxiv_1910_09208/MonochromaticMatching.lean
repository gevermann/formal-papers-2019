module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1910_09208.MonochromaticStar

import PaperLib.Combinatorics.EdgeColoring.Vizing
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `K_{r+1}`-Free Subgraphs Containing a Monochromatic Matching

This module formalizes Section 6.6 (Lemma 6.9)
of Balogh and Samotij, *An efficient container lemma* (`arXiv:1910.09208v2`), together with the
degree-or-matching dichotomy used in the proof of Claim 6.10:

1. **`K_{r+1}`-free matching-constrained graph family** (`krFreeMatchingGraphs`): finite family of
   subgraphs `G ≤ completePartiteGraph parts` on `Fin n` such that `G ⊔ M` is `K_{r+1}`-free.
2. **Monochromatic matching upper bound** (`lemma_Kr_free_matching`,
   Lemma 6.9): bounds `(krFreeMatchingGraphs r parts M).card` from above by
   `2 ^ (e(K_parts) - m * n / (2^10 * r^4))` when `parts` is balanced and `M` is an `m`-edge
   matching inside one part `P ∈ parts`.
3. **Degree-or-matching dichotomy** (`exists_maxDegree_ge_or_matching_ge`): every finite simple
   graph `H` with `D ≥ 1` has either a vertex of degree at least `D` or a matching `M ≤ H` with
   `H.edgeFinset.card ≤ D * M.edgeFinset.card` (proved via Vizing's edge-coloring theorem).

## Main declarations

- `Papers.arxiv_1910_09208.krFreeMatchingGraphs`,
  `Papers.arxiv_1910_09208.krFreeMatchingGraphs_def`,
  `Papers.arxiv_1910_09208.mem_krFreeMatchingGraphs_iff`: finite family of subgraphs
  `G ≤ completePartiteGraph parts` with `G ⊔ M` `K_{r+1}`-free.
- `Papers.arxiv_1910_09208.lemma_Kr_free_matching`: upper bound on
  `(krFreeMatchingGraphs r parts M).card` (Lemma 6.9).
- `Papers.arxiv_1910_09208.exists_maxDegree_ge_or_matching_ge`: degree-or-matching dichotomy for
  finite simple graphs.

## Source correspondence

`balogh2020.tex` (`arXiv:1910.09208v2`):
- Section 6.6 / Lemma 6.9:
  `Papers.arxiv_1910_09208.lemma_Kr_free_matching`.
- Claim 6.10 (degree-or-matching split):
  `Papers.arxiv_1910_09208.exists_maxDegree_ge_or_matching_ge`.


## Implementation notes

In `lemma_Kr_free_matching`, we handle `m = 0` directly via the edge powerset of `K_Π`, `r = 1`
with `m ≥ 1` directly (since any edge of `M` already forms a `K_2` in `G ⊔ M`), and `r = 2`
separately via the `Δ = 0` form of Janson's inequality, reserving the `0 < Δ` form for `r ≥ 3`.
-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset SimpleGraph

/-! ### 1. Monochromatic Matching Upper Bound (Lemma 6.9) -/

section LargeMatching

/-- The finite family of subgraphs `G ≤ completePartiteGraph parts` on `Fin n` such that `G ⊔ M` is
`K_{r+1}`-free. -/
noncomputable def krFreeMatchingGraphs {n : ℕ} (r : ℕ) (parts : Finset (Finset (Fin n)))
    (M : SimpleGraph (Fin n)) : Finset (SimpleGraph (Fin n)) :=
  @Finset.filter (SimpleGraph (Fin n))
    (fun G ↦ G ≤ completePartiteGraph parts ∧ (G ⊔ M).CliqueFree (r + 1))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `krFreeMatchingGraphs`. -/
lemma krFreeMatchingGraphs_def {n : ℕ} (r : ℕ) (parts : Finset (Finset (Fin n)))
    (M : SimpleGraph (Fin n)) :
    krFreeMatchingGraphs r parts M =
      @Finset.filter (SimpleGraph (Fin n))
        (fun G ↦ G ≤ completePartiteGraph parts ∧ (G ⊔ M).CliqueFree (r + 1))
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `krFreeMatchingGraphs`. -/
@[simp, grind =]
lemma mem_krFreeMatchingGraphs_iff {n r : ℕ} {parts : Finset (Finset (Fin n))}
    {M G : SimpleGraph (Fin n)} :
    G ∈ krFreeMatchingGraphs r parts M ↔
      G ≤ completePartiteGraph parts ∧ (G ⊔ M).CliqueFree (r + 1) := by
  dsimp only [krFreeMatchingGraphs]
  rw [@Finset.mem_filter _ _ (Classical.decPred _), and_iff_right (Finset.mem_univ G)]

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]

private def matchingB {n : ℕ} (parts : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj] :
    ↥M.edgeFinset × ({Q : Finset (Fin n) // Q ∈ parts.erase P} → Fin n) →
      Finset ↥(completePartiteGraph parts).edgeFinset := fun p ↦
  Finset.univ.filter fun x ↦ x.1.toFinset ⊆ p.1.1.toFinset ∪ Finset.univ.image p.2

private noncomputable def matchingMean {n : ℕ} (parts : Finset (Finset (Fin n)))
    (P : Finset (Fin n)) (M : SimpleGraph (Fin n)) [DecidableRel M.Adj] : ℝ :=
  ∑ p ∈ (Finset.univ : Finset ↥M.edgeFinset) ×ˢ
      Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1),
    (1 / 2 : ℝ) ^ #(matchingB parts P M p)

private noncomputable def matchingDelta {n : ℕ} (parts : Finset (Finset (Fin n)))
    (P : Finset (Fin n)) (M : SimpleGraph (Fin n)) [DecidableRel M.Adj] : ℝ :=
  let 𝒦 := (Finset.univ : Finset ↥M.edgeFinset) ×ˢ
    Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)
  (∑ p ∈ 𝒦, ∑ q ∈ 𝒦.filter (fun q ↦ q ≠ p ∧
      ¬ Disjoint (matchingB parts P M p) (matchingB parts P M q)),
    (1 / 2 : ℝ) ^ #(matchingB parts P M p ∪ matchingB parts P M q)) / 2

private lemma matching_card_le_half_verts {n : ℕ} {P : Finset (Fin n)}
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj]
    (hMP : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P) (hMdeg : ∀ u, M.degree u ≤ 1) :
    2 * M.edgeFinset.card ≤ P.card := by
  rw [← M.sum_degrees_eq_twice_card_edges]
  have hsum : ∑ u : Fin n, M.degree u = ∑ u ∈ P, M.degree u := by
    rw [← Finset.sum_subset (Finset.subset_univ P)]
    intro u _ huP; rw [SimpleGraph.degree_eq_zero]
    intro w hadj; exact huP (hMP u w hadj).1
  rw [hsum]
  exact (Finset.sum_le_sum fun u _ ↦ hMdeg u).trans (by simp)

private lemma matching_part_two_le {n r : ℕ} (hr : 2 ≤ r) (hn : r ^ 2 * 2 ^ (r + 3) ≤ n)
    {Q : Finset (Fin n)} (hQ : (n : ℝ) / (2 * (r : ℝ)) ≤ Q.card) : 2 ≤ Q.card := by
  have h1 : 2 * (2 * r) ≤ n := by
    have h2r3 : 4 ≤ 2 ^ (r + 3) :=
      (by norm_num : 4 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hr2 : 2 * (2 * r) ≤ r ^ 2 * 4 := by
      have : r * 1 ≤ r * r := Nat.mul_le_mul_left r (by omega); nlinarith
    exact hr2.trans ((Nat.mul_le_mul_left (r ^ 2) h2r3).trans hn)
  have h2 : (2 : ℝ) ≤ (n : ℝ) / (2 * (r : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
    exact_mod_cast h1
  exact_mod_cast h2.trans hQ

private lemma matching_edge_in_P {n : ℕ} {P : Finset (Fin n)} (M : SimpleGraph (Fin n))
    [DecidableRel M.Adj] (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P)
    (e : ↥M.edgeFinset) : ∀ u ∈ e.1, u ∈ P := fun u hu ↦ by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeFinset] at he; simp only [Sym2.mem_iff] at hu
  rcases hu with rfl | rfl
  · exact (hM_in_P u b he).1
  · exact (hM_in_P a u he).2

private lemma matching_edge_mem_K {n : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {P : Finset (Fin n)} (hP : P ∈ parts) {e : Sym2 (Fin n)}
    (he_sub : ∀ u ∈ e, u ∈ P) (he_notDiag : ¬ e.IsDiag)
    (f : {Q : Finset (Fin n) // Q ∈ parts.erase P} → Fin n)
    (hf : f ∈ Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1))
    {u w : Fin n} (hu : u ∈ e.toFinset ∪ Finset.univ.image f)
    (hw : w ∈ e.toFinset ∪ Finset.univ.image f) (huw : u ≠ w) (hne_e : s(u, w) ≠ e) :
    s(u, w) ∈ (completePartiteGraph parts).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  have hf_mem : ∀ Q : {Q : Finset (Fin n) // Q ∈ parts.erase P}, f Q ∈ Q.1 := fun Q ↦
    Fintype.mem_piFinset.mp hf Q
  have hnot_both_in_e : ¬ (u ∈ e.toFinset ∧ w ∈ e.toFinset) := fun ⟨hue, hwe⟩ ↦ by
    obtain ⟨a, b, hab, hto⟩ :=
      Finset.card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag e he_notDiag)
    have he_eq : e = s(a, b) := sym2_eq_of_toFinset_eq he_notDiag
      (by simpa [Sym2.mk_isDiag_iff] using hab) (hto.trans Sym2.toFinset_mk_eq.symm)
    rw [hto] at hue hwe; simp only [Finset.mem_insert, Finset.mem_singleton] at hue hwe
    apply hne_e; rw [he_eq, Sym2.eq_iff]
    rcases hue with rfl | rfl <;> rcases hwe with rfl | rfl <;> simp_all
  rw [Finset.mem_union] at hu hw
  rcases hu with hue | huimg <;> rcases hw with hwe | hwimg
  · exact absurd ⟨hue, hwe⟩ hnot_both_in_e
  · obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hwimg
    exact completePartiteGraph_adj_of_mem hparts_disj hP (Finset.mem_erase.mp Q.2).2
      (Finset.mem_erase.mp Q.2).1.symm (he_sub u (Sym2.mem_toFinset.mp hue)) (hf_mem Q)
  · obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp huimg
    exact completePartiteGraph_adj_of_mem hparts_disj (Finset.mem_erase.mp Q.2).2 hP
      (Finset.mem_erase.mp Q.2).1 (hf_mem Q) (he_sub w (Sym2.mem_toFinset.mp hwe))
  · obtain ⟨Q₁, _, rfl⟩ := Finset.mem_image.mp huimg
    obtain ⟨Q₂, _, rfl⟩ := Finset.mem_image.mp hwimg
    exact completePartiteGraph_adj_of_mem hparts_disj (Finset.mem_erase.mp Q₁.2).2
      (Finset.mem_erase.mp Q₂.2).2 (fun h ↦ huw (congrArg f (Subtype.ext h)))
      (hf_mem Q₁) (hf_mem Q₂)

private lemma matching_disj_ef {n : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj]
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P) (e : ↥M.edgeFinset)
    {f : {Q : Finset (Fin n) // Q ∈ parts.erase P} → Fin n}
    (hf : f ∈ Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)) :
    Disjoint e.1.toFinset (Finset.univ.image f) := by
  rw [Finset.disjoint_left]; intro u hue huimg
  obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp huimg
  exact Finset.disjoint_left.mp
    (hparts_disj hP (Finset.mem_erase.mp Q.2).2 (Finset.mem_erase.mp Q.2).1.symm)
    (matching_edge_in_P M hM_in_P e (f Q) (Sym2.mem_toFinset.mp hue))
    (Fintype.mem_piFinset.mp hf Q)

private lemma matching_B_inter_eq_e {n : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj]
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P) (e : ↥M.edgeFinset)
    {f₁ f₂ : {Q : Finset (Fin n) // Q ∈ parts.erase P} → Fin n}
    (hf₁ : f₁ ∈ Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1))
    (hf₂ : f₂ ∈ Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)) :
    #(matchingB parts P M (e, f₁) ∩ matchingB parts P M (e, f₂)) =
      ((agreeSet f₁ f₂).card + 2).choose 2 - 1 := by
  let K := completePartiteGraph parts
  let OtherParts := {Q : Finset (Fin n) // Q ∈ parts.erase P}
  have hdisj_sub : Pairwise fun Q₁ Q₂ : OtherParts ↦ Disjoint Q₁.1 Q₂.1 := fun Q₁ Q₂ hne ↦
    hparts_disj (Finset.mem_erase.mp Q₁.2).2 (Finset.mem_erase.mp Q₂.2).2
      (fun h ↦ hne (Subtype.ext h))
  have hf₁_inj := inj_of_mem_piFinset hdisj_sub (fun _ ↦ Subset.rfl) hf₁
  let W := e.1.toFinset ∪ (agreeSet f₁ f₂).image f₁
  have hW_eq :
      (e.1.toFinset ∪ Finset.univ.image f₁) ∩ (e.1.toFinset ∪ Finset.univ.image f₂) = W := by
    have himg := image_inter_eq_agree_image hdisj_sub (fun _ ↦ Subset.rfl) hf₁ hf₂
    ext x
    simp only [W, ← himg, Finset.mem_inter, Finset.mem_union]
    tauto
  have hfilter : matchingB parts P M (e, f₁) ∩ matchingB parts P M (e, f₂) =
      Finset.univ.filter (fun x : ↥K.edgeFinset ↦ x.1.toFinset ⊆ W) := by
    ext x; simp only [matchingB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      ← hW_eq, Finset.subset_inter_iff]
  have he_notDiag := M.not_isDiag_of_mem_edgeFinset e.2
  rw [hfilter, card_filter_toFinset_subset_bij _ (fun _ hx ↦ K.not_isDiag_of_mem_edgeFinset hx)
    W ((W.powersetCard 2).erase e.1.toFinset)
    (fun x hx hsub ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
      have hxe := sym2_eq_of_toFinset_eq (K.not_isDiag_of_mem_edgeFinset hx) he_notDiag heq
      have h1 : x ∈ K.edgeFinset := hx; have h2 : e.1 ∈ M.edgeFinset := e.2
      rw [hxe] at h1; induction he_val : e.1 using Sym2.ind with | _ a b =>
      rw [he_val, SimpleGraph.mem_edgeFinset] at h1 h2
      exact (completePartiteGraph_adj parts a b).mp h1 |>.2 P hP (hM_in_P a b h2),
      Finset.mem_powersetCard.mpr ⟨hsub,
        Sym2.card_toFinset_of_not_isDiag x (K.not_isDiag_of_mem_edgeFinset hx)⟩⟩)
    (fun t ht ↦ by
      rw [Finset.mem_erase, Finset.mem_powersetCard] at ht
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp ht.2.2
      have hsub1 : W ⊆ e.1.toFinset ∪ Finset.univ.image f₁ :=
        Finset.union_subset_union_right (Finset.image_subset_image (Finset.subset_univ _))
      exact ⟨s(u, w), matching_edge_mem_K hparts_disj hP (matching_edge_in_P M hM_in_P e)
          he_notDiag f₁ hf₁
          (hsub1 (ht.2.1 (Finset.mem_insert_self u {w})))
          (hsub1 (ht.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))) huw
          (fun h ↦ ht.1 (h ▸ Sym2.toFinset_mk_eq.symm)),
        Sym2.toFinset_mk_eq, by simpa [Sym2.toFinset_mk_eq] using ht.2.1⟩)]
  have he_mem_W : e.1.toFinset ∈ W.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, M.card_toFinset_mem_edgeFinset e⟩
  have hdW : Disjoint e.1.toFinset ((agreeSet f₁ f₂).image f₁) :=
    Finset.disjoint_of_subset_right (Finset.image_subset_image (Finset.subset_univ _))
      (matching_disj_ef hparts_disj hP M hM_in_P e hf₁)
  rw [Finset.card_erase_of_mem he_mem_W, Finset.card_powersetCard,
    Finset.card_union_of_disjoint hdW, M.card_toFinset_mem_edgeFinset e,
    Finset.card_image_of_injective _ hf₁_inj, add_comm]

private lemma matching_B_inter_ne_e {n : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj]
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P) (hM_deg : ∀ u, M.degree u ≤ 1)
    {e₁ e₂ : ↥M.edgeFinset} (hne : e₁ ≠ e₂)
    {f₁ f₂ : {Q : Finset (Fin n) // Q ∈ parts.erase P} → Fin n}
    (hf₁ : f₁ ∈ Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1))
    (hf₂ : f₂ ∈ Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)) :
    #(matchingB parts P M (e₁, f₁) ∩ matchingB parts P M (e₂, f₂)) =
      (agreeSet f₁ f₂).card.choose 2 := by
  let K := completePartiteGraph parts
  let OtherParts := {Q : Finset (Fin n) // Q ∈ parts.erase P}
  have hdisj_sub : Pairwise fun Q₁ Q₂ : OtherParts ↦ Disjoint Q₁.1 Q₂.1 := fun Q₁ Q₂ hne' ↦
    hparts_disj (Finset.mem_erase.mp Q₁.2).2 (Finset.mem_erase.mp Q₂.2).2
      (fun h ↦ hne' (Subtype.ext h))
  have hf₁_inj := inj_of_mem_piFinset hdisj_sub (fun _ ↦ Subset.rfl) hf₁
  have he_disj : Disjoint e₁.1.toFinset e₂.1.toFinset := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have hsub : {e₁.1, e₂.1} ⊆ M.incidenceFinset u := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact SimpleGraph.mem_incidenceFinset.mpr
          ⟨M.mem_edgeFinset.mp e₁.2, Sym2.mem_toFinset.mp hu1⟩
      · exact SimpleGraph.mem_incidenceFinset.mpr
          ⟨M.mem_edgeFinset.mp e₂.2, Sym2.mem_toFinset.mp hu2⟩
    have h2 :=
      (Finset.card_pair (Subtype.coe_ne_coe.mpr hne)).symm.trans_le (Finset.card_le_card hsub)
    rw [M.card_incidenceFinset_eq_degree] at h2
    exact absurd h2 (not_le_of_gt (Nat.lt_succ_of_le (hM_deg u)))
  let W := (agreeSet f₁ f₂).image f₁
  have hW_eq : (e₁.1.toFinset ∪ Finset.univ.image f₁) ∩
      (e₂.1.toFinset ∪ Finset.univ.image f₂) = W := by
    have himg := image_inter_eq_agree_image hdisj_sub (fun _ ↦ Subset.rfl) hf₁ hf₂
    have hd0 := Finset.disjoint_left.mp he_disj
    have hd1 := Finset.disjoint_left.mp (matching_disj_ef hparts_disj hP M hM_in_P e₁ hf₂)
    have hd2 := Finset.disjoint_left.mp (matching_disj_ef hparts_disj hP M hM_in_P e₂ hf₁)
    ext x
    simp only [W, ← himg, Finset.mem_inter, Finset.mem_union]
    have h0 := @hd0 x; have h1 := @hd1 x; have h2 := @hd2 x
    tauto
  have hfilter : matchingB parts P M (e₁, f₁) ∩ matchingB parts P M (e₂, f₂) =
      Finset.univ.filter (fun x : ↥K.edgeFinset ↦ x.1.toFinset ⊆ W) := by
    ext x; simp only [matchingB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      ← hW_eq, Finset.subset_inter_iff]
  rw [hfilter, card_filter_toFinset_subset_bij _ (fun _ hx ↦ K.not_isDiag_of_mem_edgeFinset hx)
    W (W.powersetCard 2)
    (fun x hx hsub ↦ Finset.mem_powersetCard.mpr ⟨hsub,
      Sym2.card_toFinset_of_not_isDiag x (K.not_isDiag_of_mem_edgeFinset hx)⟩)
    (fun t ht ↦ by
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp ht.2
      have hsub1 : W ⊆ e₁.1.toFinset ∪ Finset.univ.image f₁ :=
        (Finset.image_subset_image (Finset.subset_univ _)).trans Finset.subset_union_right
      have huW : u ∈ W := ht.1 (Finset.mem_insert_self u {w})
      have hwW : w ∈ W := ht.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      have hne_e₁ : s(u, w) ≠ e₁.1 := fun heq ↦
        Finset.disjoint_left.mp (matching_disj_ef hparts_disj hP M hM_in_P e₁ hf₁)
          (by rw [← heq, Sym2.toFinset_mk_eq]; simp)
          (Finset.image_subset_image (Finset.subset_univ _) huW)
      exact ⟨s(u, w), matching_edge_mem_K hparts_disj hP (matching_edge_in_P M hM_in_P e₁)
          (M.not_isDiag_of_mem_edgeFinset e₁.2) f₁ hf₁
          (hsub1 huW) (hsub1 hwW) huw hne_e₁,
        Sym2.toFinset_mk_eq, by simpa [Sym2.toFinset_mk_eq] using ht.1⟩),
    Finset.card_powersetCard, Finset.card_image_of_injective _ hf₁_inj]

private lemma matching_B_card {n r : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj]
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P)
    {p : ↥M.edgeFinset × ({Q : Finset (Fin n) // Q ∈ parts.erase P} → Fin n)}
    (hp : p.2 ∈ Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)) :
    #(matchingB parts P M p) = (r + 1).choose 2 - 1 := by
  rcases p with ⟨e, f⟩
  have h := matching_B_inter_eq_e hparts_disj hP M hM_in_P e hp hp
  have hr1 : 1 ≤ r := by rw [← hparts_card]; exact Finset.card_pos.mpr ⟨P, hP⟩
  rw [Finset.inter_self, agreeSet_self, Finset.card_univ, Fintype.card_coe,
    Finset.card_erase_of_mem hP, hparts_card, show r - 1 + 2 = r + 1 by omega] at h
  exact h

private lemma matching_mu_eq {n r m : ℕ} {parts : Finset (Finset (Fin n))}
    (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj] (hM_card : M.edgeFinset.card = m)
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P) :
    matchingMean parts P M =
      (m : ℝ) * ((∏ Q : {Q : Finset (Fin n) // Q ∈ parts.erase P}, Q.1.card : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ ((r + 1).choose 2 - 1) := by
  let OtherParts := {Q : Finset (Fin n) // Q ∈ parts.erase P}
  let 𝒦 := (Finset.univ : Finset ↥M.edgeFinset) ×ˢ Fintype.piFinset (fun Q : OtherParts ↦ Q.1)
  have h𝒦_card : 𝒦.card = m * ∏ Q : OtherParts, Q.1.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, hM_card, Fintype.card_piFinset]
  dsimp only [matchingMean]
  rw [Finset.sum_congr rfl (fun p hp ↦ by
      rw [matching_B_card hparts_card hparts_disj hP M hM_in_P (Finset.mem_product.mp hp).2]),
    Finset.sum_const, h𝒦_card, nsmul_eq_mul, Nat.cast_mul]

private lemma matching_mu_half_ge {n r m N : ℕ} (hr : 2 ≤ r) (hn : r ^ 2 * 2 ^ (r + 3) ≤ n)
    (hN : ((n : ℝ) / (2 * (r : ℝ))) ^ (r - 1) ≤ (N : ℝ)) :
    (m : ℝ) * (n : ℝ) / (16 * (r : ℝ)) ≤
      (m : ℝ) * (N : ℝ) * (1 / 2 : ℝ) ^ ((r + 1).choose 2 - 1) / 2 := by
  have hmono := nat_le_of_step_le (g := fun ℓ ↦
      ((n : ℝ) / (2 * (r : ℝ))) ^ (ℓ - 1) * (1 / 2 : ℝ) ^ ((ℓ + 1).choose 2)) hr
      fun k _ hkr ↦ by
    have h2kr : 2 * r * 2 ^ (k + 1) ≤ n :=
      ((Nat.mul_le_mul (by rw [sq]; exact Nat.mul_le_mul_right r hr)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).trans hn
    have hfac : 1 ≤ ((n : ℝ) / (2 * (r : ℝ))) * (1 / 2 : ℝ) ^ (k + 1) := by
      have hcast : 2 * (r : ℝ) * (2 : ℝ) ^ (k + 1) ≤ (n : ℝ) := by exact_mod_cast h2kr
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, one_le_div (by positivity)]
      exact hcast
    calc ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 1) * (1 / 2 : ℝ) ^ ((k + 1).choose 2)
        ≤ (((n : ℝ) / (2 * (r : ℝ))) ^ (k - 1) * (1 / 2 : ℝ) ^ ((k + 1).choose 2)) *
            (((n : ℝ) / (2 * (r : ℝ))) * (1 / 2 : ℝ) ^ (k + 1)) :=
          le_mul_of_one_le_right (by positivity) hfac
      _ = ((n : ℝ) / (2 * (r : ℝ))) ^ (k + 1 - 1) * (1 / 2 : ℝ) ^ ((k + 1 + 1).choose 2) := by
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, choose_two_succ (k + 1),
            pow_add]; ring
  have h3 : 3 ≤ (r + 1).choose 2 :=
    (by norm_num : 3 ≤ (2 + 1 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
  have hpow_c : (1 / 2 : ℝ) ^ ((r + 1).choose 2 - 1) / 2 = (1 / 2 : ℝ) ^ ((r + 1).choose 2) := by
    rw [div_eq_mul_inv, ← one_div, ← pow_succ, Nat.sub_add_cancel (by omega)]
  calc (m : ℝ) * (n : ℝ) / (16 * (r : ℝ))
      = (m : ℝ) *
          (((n : ℝ) / (2 * (r : ℝ))) ^ (2 - 1) * (1 / 2 : ℝ) ^ ((2 + 1).choose 2)) := by
        norm_num; ring
    _ ≤ (m : ℝ) * (((n : ℝ) / (2 * (r : ℝ))) ^ (r - 1) * (1 / 2 : ℝ) ^ ((r + 1).choose 2)) :=
        mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg m)
    _ ≤ (m : ℝ) * ((N : ℝ) * (1 / 2 : ℝ) ^ ((r + 1).choose 2)) := by gcongr
    _ = (m : ℝ) * (N : ℝ) * (1 / 2 : ℝ) ^ ((r + 1).choose 2 - 1) / 2 := by
        rw [← hpow_c]; ring

private lemma matching_agree_cnt_le {n r N : ℕ} (hr : 2 ≤ r) (hn : r ^ 2 * 2 ^ (r + 3) ≤ n)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_bal : ∀ Q ∈ parts, (n : ℝ) / (2 * (r : ℝ)) ≤ Q.card)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (hN : N = ∏ Q : {Q : Finset (Fin n) // Q ∈ parts.erase P}, Q.1.card)
    (f₁ : {Q : Finset (Fin n) // Q ∈ parts.erase P} → Fin n) (k : ℕ) :
    (#((Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)).filter
        fun f₂ ↦ (agreeSet f₁ f₂).card = k) : ℝ) ≤
      (r : ℝ) ^ k * (N : ℝ) * ((2 * (r : ℝ)) / (n : ℝ)) ^ k := by
  let OtherParts := {Q : Finset (Fin n) // Q ∈ parts.erase P}
  have hOther_card : Fintype.card OtherParts = r - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hP, hparts_card]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < r ^ 2 * 2 ^ (r + 3) := Nat.mul_pos (pow_pos (by omega) 2) (by positivity)
    exact_mod_cast this.trans_le hn
  have h1 : (#((Fintype.piFinset (fun Q : OtherParts ↦ Q.1)).filter
        fun f₂ ↦ (agreeSet f₁ f₂).card = k) : ℝ) ≤
      ∑ S ∈ (Finset.univ : Finset OtherParts).powersetCard k,
        ((∏ i ∈ Finset.univ \ S, i.1.card : ℕ) : ℝ) := by
    exact_mod_cast card_filter_agree_eq_le (fun Q : OtherParts ↦ Q.1) f₁ k
  have hS_term : ∀ S ∈ (Finset.univ : Finset OtherParts).powersetCard k,
      ((∏ i ∈ Finset.univ \ S, i.1.card : ℕ) : ℝ) ≤
        (N : ℝ) * ((2 * (r : ℝ)) / (n : ℝ)) ^ k := fun S hS ↦ by
    rw [Finset.mem_powersetCard] at hS
    have hprod_split : (∏ i ∈ Finset.univ \ S, i.1.card) * (∏ i ∈ S, i.1.card) = N := by
      rw [Finset.prod_sdiff hS.1, hN]
    have hS_lower : ((n : ℝ) / (2 * (r : ℝ))) ^ k ≤ (∏ i ∈ S, (i.1.card : ℝ)) := by
      rw [← hS.2, ← Finset.prod_const]
      gcongr with i _
      exact hparts_bal i.1 (Finset.mem_erase.mp i.2).2
    have hcast : ((∏ i ∈ Finset.univ \ S, i.1.card : ℕ) : ℝ) *
          (∏ i ∈ S, (i.1.card : ℝ)) = (N : ℝ) := by exact_mod_cast hprod_split
    have hmul : ((∏ i ∈ Finset.univ \ S, i.1.card : ℕ) : ℝ) *
          ((n : ℝ) / (2 * (r : ℝ))) ^ k ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hS_lower (Nat.cast_nonneg _)).trans_eq hcast
    calc ((∏ i ∈ Finset.univ \ S, i.1.card : ℕ) : ℝ)
        = ((∏ i ∈ Finset.univ \ S, i.1.card : ℕ) : ℝ) *
            (((n : ℝ) / (2 * (r : ℝ))) ^ k * ((2 * (r : ℝ)) / (n : ℝ)) ^ k) := by
          rw [← mul_pow, show ((n : ℝ) / (2 * (r : ℝ))) * ((2 * (r : ℝ)) / (n : ℝ)) = 1
            by field_simp [hn_pos.ne', hr_pos.ne'], one_pow, mul_one]
      _ ≤ (N : ℝ) * ((2 * (r : ℝ)) / (n : ℝ)) ^ k := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul (by positivity)
  have hsum_le := h1.trans (Finset.sum_le_sum hS_term)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, hOther_card,
    nsmul_eq_mul, ← mul_assoc] at hsum_le
  have hch : ((r - 1).choose k : ℝ) ≤ (r : ℝ) ^ k := by
    exact_mod_cast (Nat.choose_le_pow (r - 1) k).trans (Nat.pow_le_pow_left (Nat.sub_le r 1) k)
  exact hsum_le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg N)) (by positivity))

private lemma matching_delta_pos {n r m : ℕ} (hr : 3 ≤ r) (hn : r ^ 2 * 2 ^ (r + 3) ≤ n)
    (hm_pos : 0 < m)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hparts_bal : ∀ Q ∈ parts, (n : ℝ) / (2 * (r : ℝ)) ≤ Q.card)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj] (hM_card : M.edgeFinset.card = m)
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P) :
    0 < matchingDelta parts P M := by
  dsimp only [matchingDelta]
  let OtherParts := {Q : Finset (Fin n) // Q ∈ parts.erase P}
  let 𝒦_out := Fintype.piFinset (fun Q : OtherParts ↦ Q.1)
  let 𝒦 := (Finset.univ : Finset ↥M.edgeFinset) ×ˢ 𝒦_out
  have hOther_card : Fintype.card OtherParts = r - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hP, hparts_card]
  have hQ2 : ∀ Q ∈ parts, 2 ≤ Q.card := fun Q hQ ↦
    matching_part_two_le (by omega) hn (hparts_bal Q hQ)
  obtain ⟨e₀, he₀⟩ : (Finset.univ : Finset ↥M.edgeFinset).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_coe, hM_card]; exact hm_pos
  obtain ⟨f₀, hf₀⟩ : 𝒦_out.Nonempty := by
    rw [← Finset.card_pos, Fintype.card_piFinset]
    exact Finset.prod_pos fun Q _ ↦ Nat.lt_of_lt_of_le (by norm_num)
      (hQ2 Q.1 (Finset.mem_erase.mp Q.2).2)
  obtain ⟨Q₀, _⟩ : (Finset.univ : Finset OtherParts).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hOther_card]; omega
  obtain ⟨y, hyQ, hy_ne⟩ := Finset.exists_mem_ne
    (by exact_mod_cast hQ2 Q₀.1 (Finset.mem_erase.mp Q₀.2).2 : 1 < Q₀.1.card) (f₀ Q₀)
  let f₁ := Function.update f₀ Q₀ y
  have hf₁ : f₁ ∈ 𝒦_out := Fintype.mem_piFinset.mpr fun Q ↦ by
    by_cases hQQ : Q = Q₀
    · subst hQQ; simpa [f₁] using hyQ
    · simp [f₁, hQQ, Fintype.mem_piFinset.mp hf₀ Q]
  have hagree1 : 1 ≤ (agreeSet f₀ f₁).card := by
    have hsub : Finset.univ.erase Q₀ ⊆ agreeSet f₀ f₁ := fun Q hQ ↦
      mem_agreeSet_iff.mpr (by simp [f₁, (Finset.mem_erase.mp hQ).1])
    calc 1 ≤ r - 2 := by omega
      _ = (Finset.univ.erase Q₀).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hOther_card]; omega
      _ ≤ (agreeSet f₀ f₁).card := Finset.card_le_card hsub
  have hdisj : ¬ Disjoint (matchingB parts P M (e₀, f₀)) (matchingB parts P M (e₀, f₁)) := by
    rw [Finset.not_disjoint_iff_nonempty_inter, ← Finset.card_pos,
      matching_B_inter_eq_e hparts_disj hP M hM_in_P e₀ hf₀ hf₁]
    have := Nat.choose_le_choose 2 (by omega : 3 ≤ (agreeSet f₀ f₁).card + 2)
    rw [show (3 : ℕ).choose 2 = 3 by norm_num] at this; omega
  have hsingle : (1 / 2 : ℝ) ^ #(matchingB parts P M (e₀, f₀) ∪ matchingB parts P M (e₀, f₁)) ≤
      ∑ q ∈ 𝒦.filter (fun q ↦ q ≠ (e₀, f₀) ∧
          ¬ Disjoint (matchingB parts P M (e₀, f₀)) (matchingB parts P M q)),
        (1 / 2 : ℝ) ^ #(matchingB parts P M (e₀, f₀) ∪ matchingB parts P M q) :=
    Finset.single_le_sum
      (f := fun q ↦ (1 / 2 : ℝ) ^ #(matchingB parts P M (e₀, f₀) ∪ matchingB parts P M q))
      (fun _ _ ↦ by positivity)
      (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨he₀, hf₁⟩,
          fun h ↦ hy_ne (by simpa [f₁] using congrFun (congrArg Prod.snd h) Q₀), hdisj⟩)
  have hdouble : ∑ q ∈ 𝒦.filter (fun q ↦ q ≠ (e₀, f₀) ∧
          ¬ Disjoint (matchingB parts P M (e₀, f₀)) (matchingB parts P M q)),
          (1 / 2 : ℝ) ^ #(matchingB parts P M (e₀, f₀) ∪ matchingB parts P M q) ≤
      ∑ p ∈ 𝒦, ∑ q ∈ 𝒦.filter (fun q ↦ q ≠ p ∧
          ¬ Disjoint (matchingB parts P M p) (matchingB parts P M q)),
        (1 / 2 : ℝ) ^ #(matchingB parts P M p ∪ matchingB parts P M q) :=
    Finset.single_le_sum
      (f := fun p ↦ ∑ q ∈ 𝒦.filter (fun q ↦ q ≠ p ∧
        ¬ Disjoint (matchingB parts P M p) (matchingB parts P M q)),
        (1 / 2 : ℝ) ^ #(matchingB parts P M p ∪ matchingB parts P M q))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.mem_product.mpr ⟨he₀, hf₀⟩)
  have hterm_pos :
      0 < (1 / 2 : ℝ) ^ #(matchingB parts P M (e₀, f₀) ∪ matchingB parts P M (e₀, f₁)) := by
    positivity
  linarith

private lemma matching_S_comb_le {n r m : ℕ} (hr : 3 ≤ r) (hn : r ^ 2 * 2 ^ (r + 3) ≤ n)
    (hm_pos : 0 < m) (h2mn : 2 * m ≤ n) :
    let S_a := ∑ k ∈ Finset.Icc 1 (r - 2),
      ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1)
    let S_b := ∑ k ∈ Finset.Icc 2 (r - 1),
      ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ (k.choose 2)
    (1 / (m : ℝ)) * S_a + S_b ≤ 258 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ)) := by
  intro S_a S_b
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < r ^ 2 * 2 ^ (r + 3) := Nat.mul_pos (pow_pos (by omega) 2) (by positivity)
    exact_mod_cast this.trans_le hn
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hSa_split : S_a =
      ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ 1 * (2 : ℝ) ^ ((1 + 2).choose 2 - 1) +
        ∑ k ∈ Finset.Icc 2 (r - 2),
          ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1) := by
    dsimp only [S_a]
    rw [show Finset.Icc 1 (r - 2) = insert 1 (Finset.Icc 2 (r - 2)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  have hk1_term : (1 / (m : ℝ)) *
      (((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ 1 * (2 : ℝ) ^ ((1 + 2).choose 2 - 1)) =
      8 * (r : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ)) := by
    rw [show (1 + 2 : ℕ).choose 2 - 1 = 2 by norm_num]; ring
  have hm1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_rpos]; exact_mod_cast hm_pos
  have hSa_tail : (1 / (m : ℝ)) * (∑ k ∈ Finset.Icc 2 (r - 2),
        ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1)) ≤
      ∑ k ∈ Finset.Icc 2 (r - 1),
        ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1) := by
    refine (mul_le_mul_of_nonneg_right hm1 (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans ?_
    rw [one_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ ↦ by positivity)
  have hSb_le : S_b ≤ ∑ k ∈ Finset.Icc 2 (r - 1),
      ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by
        have h1 := choose_two_succ k
        have h2 : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := choose_two_succ (k + 1)
        omega)) (by positivity)
  have hadd_sum : ∑ k ∈ Finset.Icc 2 (r - 1),
        ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1) +
      ∑ k ∈ Finset.Icc 2 (r - 1),
        ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1) =
      ∑ k ∈ Finset.Icc 2 (r - 1),
        ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpos : 1 ≤ (k + 2).choose 2 :=
      (by decide : 1 ≤ (2 + 2 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
    have h2pow : (2 : ℝ) ^ ((k + 2).choose 2 - 1) + (2 : ℝ) ^ ((k + 2).choose 2 - 1) =
        (2 : ℝ) ^ ((k + 2).choose 2) := by
      conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
      ring
    rw [← mul_add, h2pow]
  let fk : ℕ → ℝ := fun k ↦ ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2)
  have hfk_step : ∀ k, 2 ≤ k → k < r - 1 → fk (k + 1) ≤ (1 / 2 : ℝ) * fk k :=
      fun k _ hk_lt ↦ by
    have hrat : (r : ℝ) ^ 2 * (2 : ℝ) ^ (k + 3) / (n : ℝ) ≤ 1 / 2 := by
      have hcast : (r : ℝ) ^ 2 * (2 : ℝ) ^ (k + 4) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_left (r ^ 2)
          (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hn
      rw [show k + 4 = (k + 3) + 1 by omega, pow_succ (2 : ℝ) (k + 3)] at hcast
      rw [div_le_iff₀ hn_rpos]; linarith
    dsimp only [fk]
    rw [choose_two_succ (k + 2), pow_add (2 : ℝ), pow_succ ((2 * (r : ℝ) ^ 2) / (n : ℝ)) k]
    have heq : ((2 * (r : ℝ) ^ 2 / (n : ℝ)) ^ k * (2 * (r : ℝ) ^ 2 / (n : ℝ))) *
          ((2 : ℝ) ^ ((k + 2).choose 2) * (2 : ℝ) ^ (k + 2)) =
        ((r : ℝ) ^ 2 * (2 : ℝ) ^ (k + 3) / (n : ℝ)) *
          ((2 * (r : ℝ) ^ 2 / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2)) := by
      rw [pow_succ _ (k + 2)]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hrat (by positivity)
  have hgeo := sum_Icc_le_two_mul_of_ratio_half (by positivity : 0 ≤ fk 2) hfk_step
  rw [show 2 * fk 2 = 512 * (r : ℝ) ^ 4 / (n : ℝ) ^ 2 by
    dsimp only [fk]; rw [show (2 + 2 : ℕ).choose 2 = 6 by decide]; ring] at hgeo
  have h512 : 512 * (r : ℝ) ^ 4 / (n : ℝ) ^ 2 ≤ 256 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ)) := by
    have h2mn' : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2mn
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_rpos) (mul_pos hm_rpos hn_rpos)]
    calc 512 * (r : ℝ) ^ 4 * ((m : ℝ) * (n : ℝ))
        = (256 * (r : ℝ) ^ 4 * (n : ℝ)) * (2 * (m : ℝ)) := by ring
      _ ≤ (256 * (r : ℝ) ^ 4 * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left h2mn' (by positivity)
      _ = 256 * (r : ℝ) ^ 4 * (n : ℝ) ^ 2 := by ring
  have hr4 : 8 * (r : ℝ) ^ 2 ≤ 2 * (r : ℝ) ^ 4 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
    have : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (r : ℝ)]
  have h8r := div_le_div_of_nonneg_right hr4 (by positivity : 0 ≤ (m : ℝ) * (n : ℝ))
  calc (1 / (m : ℝ)) * S_a + S_b
      = (1 / (m : ℝ)) *
            (((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ 1 * (2 : ℝ) ^ ((1 + 2).choose 2 - 1)) +
          (1 / (m : ℝ)) * (∑ k ∈ Finset.Icc 2 (r - 2),
            ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1)) + S_b := by
          rw [hSa_split, mul_add]
    _ ≤ 8 * (r : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ)) + 512 * (r : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
          rw [hk1_term]; linarith [hSa_tail, hSb_le, hadd_sum, hgeo]
    _ ≤ 2 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ)) +
          256 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ)) :=
          add_le_add h8r h512
    _ = 258 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ)) := by ring

private lemma matching_same_edge_le {n r N : ℕ} (hr : 3 ≤ r) (hn : r ^ 2 * 2 ^ (r + 3) ≤ n)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hparts_bal : ∀ Q ∈ parts, (n : ℝ) / (2 * (r : ℝ)) ≤ Q.card)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj]
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P)
    (hN : N = ∏ Q : {Q : Finset (Fin n) // Q ∈ parts.erase P}, Q.1.card)
    (e₁ : ↥M.edgeFinset) {f₁ : {Q : Finset (Fin n) // Q ∈ parts.erase P} → Fin n}
    (hf₁ : f₁ ∈ Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)) :
    let 𝒦 := (Finset.univ : Finset ↥M.edgeFinset) ×ˢ
      Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)
    let c_K := (r + 1).choose 2 - 1
    (∑ q ∈ (𝒦.filter fun q ↦ q ≠ (e₁, f₁) ∧
        ¬ Disjoint (matchingB parts P M (e₁, f₁)) (matchingB parts P M q)).filter
          (fun q ↦ q.1 = e₁),
        (1 / 2 : ℝ) ^ #(matchingB parts P M (e₁, f₁) ∪ matchingB parts P M q)) ≤
      (N : ℝ) * ((1 / 2 : ℝ) ^ c_K) ^ 2 * ∑ k ∈ Finset.Icc 1 (r - 2),
        ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1) := by
  intro 𝒦 c_K
  let OtherParts := {Q : Finset (Fin n) // Q ∈ parts.erase P}
  let 𝒦_out := Fintype.piFinset (fun Q : OtherParts ↦ Q.1)
  let ℱ_same := (𝒦.filter fun q ↦ q ≠ (e₁, f₁) ∧
    ¬ Disjoint (matchingB parts P M (e₁, f₁)) (matchingB parts P M q)).filter (fun q ↦ q.1 = e₁)
  have hOther_card : Fintype.card OtherParts = r - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hP, hparts_card]
  have hmaps_a : ∀ q ∈ ℱ_same, (agreeSet f₁ q.2).card ∈ Finset.Icc 1 (r - 2) := by
    rintro ⟨e₂, f₂⟩ hq
    dsimp only
    have hqm := Finset.mem_filter.mp hq
    have hq_in := Finset.mem_filter.mp hqm.1
    have heq : e₂ = e₁ := hqm.2; subst heq
    have hf₂ := (Finset.mem_product.mp hq_in.1).2
    have hpos : 0 < #(matchingB parts P M (e₂, f₁) ∩ matchingB parts P M (e₂, f₂)) := by
      rw [Finset.card_pos, ← Finset.not_disjoint_iff_nonempty_inter]; exact hq_in.2.2
    rw [matching_B_inter_eq_e hparts_disj hP M hM_in_P e₂ hf₁ hf₂] at hpos
    have hk1 : 1 ≤ (agreeSet f₁ f₂).card := by
      by_contra hlt; push Not at hlt
      rw [show (agreeSet f₁ f₂).card = 0 by omega] at hpos; norm_num at hpos
    have hk_lt : (agreeSet f₁ f₂).card < r - 1 := by
      by_contra hge
      have hle := Finset.card_le_univ (agreeSet f₁ f₂); rw [hOther_card] at hle
      exact hq_in.2.1
        (Prod.ext rfl
          (agreeSet_eq_univ_of_card_eq (f := f₁) (g := f₂) (by rw [hOther_card]; omega)).symm)
    exact Finset.mem_Icc.mpr ⟨hk1, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_a, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hcongr : (∑ q ∈ ℱ_same.filter (fun q ↦ (agreeSet f₁ q.2).card = k),
        (1 / 2 : ℝ) ^ #(matchingB parts P M (e₁, f₁) ∪ matchingB parts P M q)) =
      ∑ _ ∈ ℱ_same.filter (fun q ↦ (agreeSet f₁ q.2).card = k),
        (1 / 2 : ℝ) ^ (2 * c_K - ((k + 2).choose 2 - 1)) := by
    refine Finset.sum_congr rfl fun ⟨e₂, f₂⟩ hq ↦ ?_
    have hqm := Finset.mem_filter.mp hq
    have hsm := Finset.mem_filter.mp hqm.1
    have heq : e₂ = e₁ := hsm.2; subst heq
    have hqp := Finset.mem_filter.mp hsm.1
    have hu := Finset.card_union_add_card_inter
      (matchingB parts P M (e₂, f₁)) (matchingB parts P M (e₂, f₂))
    rw [matching_B_card hparts_card hparts_disj hP M hM_in_P hf₁,
      matching_B_card hparts_card hparts_disj hP M hM_in_P (Finset.mem_product.mp hqp.1).2,
      matching_B_inter_eq_e hparts_disj hP M hM_in_P e₂ hf₁ (Finset.mem_product.mp hqp.1).2,
      hqm.2] at hu
    congr 1; omega
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard_f : #(ℱ_same.filter fun q ↦ (agreeSet f₁ q.2).card = k) ≤
      #(𝒦_out.filter fun f₂ ↦ (agreeSet f₁ f₂).card = k) :=
    Finset.card_le_card_of_injOn (fun q ↦ q.2)
      (fun q hq ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hq).1).1).1).2, (Finset.mem_filter.mp hq).2⟩)
      (fun q₁ h2 q₂ h3 heq ↦
        Prod.ext ((Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).2.symm) heq)
  have hcard_fr := (Nat.cast_le.mpr hcard_f).trans
    (matching_agree_cnt_le (by omega) hn hparts_card hparts_bal hP hN f₁ k)
  have hch_le : (k + 2).choose 2 - 1 ≤ 2 * c_K := by
    have := Nat.choose_le_choose 2 (by omega : k + 2 ≤ r + 1); dsimp only [c_K]; omega
  have hpow_eq : (1 / 2 : ℝ) ^ (2 * c_K - ((k + 2).choose 2 - 1)) =
      ((1 / 2 : ℝ) ^ c_K) ^ 2 * (2 : ℝ) ^ ((k + 2).choose 2 - 1) := by
    rw [half_pow_sub hch_le, pow_mul, ← pow_mul]; ring_nf
  calc (#(ℱ_same.filter fun q ↦ (agreeSet f₁ q.2).card = k) : ℝ) *
        (1 / 2 : ℝ) ^ (2 * c_K - ((k + 2).choose 2 - 1))
      ≤ ((r : ℝ) ^ k * (N : ℝ) * ((2 * (r : ℝ)) / (n : ℝ)) ^ k) *
          (((1 / 2 : ℝ) ^ c_K) ^ 2 * (2 : ℝ) ^ ((k + 2).choose 2 - 1)) := by
        rw [← hpow_eq]; exact mul_le_mul_of_nonneg_right hcard_fr (by positivity)
    _ = (N : ℝ) * ((1 / 2 : ℝ) ^ c_K) ^ 2 *
          (((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1)) := by
        rw [show ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k =
          (r : ℝ) ^ k * ((2 * (r : ℝ)) / (n : ℝ)) ^ k by rw [← mul_pow]; ring_nf]; ring

private lemma matching_diff_edge_le {n r m N : ℕ} (hr : 3 ≤ r) (hn : r ^ 2 * 2 ^ (r + 3) ≤ n)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hparts_bal : ∀ Q ∈ parts, (n : ℝ) / (2 * (r : ℝ)) ≤ Q.card)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj] (hM_card : M.edgeFinset.card = m)
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P) (hM_deg : ∀ u, M.degree u ≤ 1)
    (hN : N = ∏ Q : {Q : Finset (Fin n) // Q ∈ parts.erase P}, Q.1.card)
    (e₁ : ↥M.edgeFinset) {f₁ : {Q : Finset (Fin n) // Q ∈ parts.erase P} → Fin n}
    (hf₁ : f₁ ∈ Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)) :
    let 𝒦 := (Finset.univ : Finset ↥M.edgeFinset) ×ˢ
      Fintype.piFinset (fun Q : {Q : Finset (Fin n) // Q ∈ parts.erase P} ↦ Q.1)
    let c_K := (r + 1).choose 2 - 1
    (∑ q ∈ (𝒦.filter fun q ↦ q ≠ (e₁, f₁) ∧
        ¬ Disjoint (matchingB parts P M (e₁, f₁)) (matchingB parts P M q)).filter
          (fun q ↦ q.1 ≠ e₁),
        (1 / 2 : ℝ) ^ #(matchingB parts P M (e₁, f₁) ∪ matchingB parts P M q)) ≤
      (N : ℝ) * ((1 / 2 : ℝ) ^ c_K) ^ 2 * ((m : ℝ) * ∑ k ∈ Finset.Icc 2 (r - 1),
        ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ (k.choose 2)) := by
  intro 𝒦 c_K
  let OtherParts := {Q : Finset (Fin n) // Q ∈ parts.erase P}
  let 𝒦_out := Fintype.piFinset (fun Q : OtherParts ↦ Q.1)
  let ℱ_diff := (𝒦.filter fun q ↦ q ≠ (e₁, f₁) ∧
    ¬ Disjoint (matchingB parts P M (e₁, f₁)) (matchingB parts P M q)).filter (fun q ↦ q.1 ≠ e₁)
  have hOther_card : Fintype.card OtherParts = r - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hP, hparts_card]
  have hmaps_b : ∀ q ∈ ℱ_diff, (agreeSet f₁ q.2).card ∈ Finset.Icc 2 (r - 1) := by
    rintro ⟨e₂, f₂⟩ hq
    dsimp only
    have hqm := Finset.mem_filter.mp hq
    have hq_in := Finset.mem_filter.mp hqm.1
    have hpos : 0 < #(matchingB parts P M (e₁, f₁) ∩ matchingB parts P M (e₂, f₂)) := by
      rw [Finset.card_pos, ← Finset.not_disjoint_iff_nonempty_inter]; exact hq_in.2.2
    rw [matching_B_inter_ne_e hparts_disj hP M hM_in_P hM_deg (fun h ↦ hqm.2 h.symm)
      hf₁ (Finset.mem_product.mp hq_in.1).2] at hpos
    have hk2 : 2 ≤ (agreeSet f₁ f₂).card := by
      by_contra hlt; push Not at hlt; rw [Nat.choose_eq_zero_of_lt hlt] at hpos; omega
    exact Finset.mem_Icc.mpr ⟨hk2, by
      have h := Finset.card_le_univ (agreeSet f₁ f₂); rwa [hOther_card] at h⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_b, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hcongr : (∑ q ∈ ℱ_diff.filter (fun q ↦ (agreeSet f₁ q.2).card = k),
        (1 / 2 : ℝ) ^ #(matchingB parts P M (e₁, f₁) ∪ matchingB parts P M q)) =
      ∑ _ ∈ ℱ_diff.filter (fun q ↦ (agreeSet f₁ q.2).card = k),
        (1 / 2 : ℝ) ^ (2 * c_K - k.choose 2) := by
    refine Finset.sum_congr rfl fun ⟨e₂, f₂⟩ hq ↦ ?_
    have hqm := Finset.mem_filter.mp hq
    have hdm := Finset.mem_filter.mp hqm.1
    have hqp := Finset.mem_filter.mp hdm.1
    have hu := Finset.card_union_add_card_inter
      (matchingB parts P M (e₁, f₁)) (matchingB parts P M (e₂, f₂))
    rw [matching_B_card hparts_card hparts_disj hP M hM_in_P hf₁,
      matching_B_card hparts_card hparts_disj hP M hM_in_P (Finset.mem_product.mp hqp.1).2,
      matching_B_inter_ne_e hparts_disj hP M hM_in_P hM_deg (fun h ↦ hdm.2 h.symm)
        hf₁ (Finset.mem_product.mp hqp.1).2, hqm.2] at hu
    congr 1; omega
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard_q : #(ℱ_diff.filter fun q ↦ (agreeSet f₁ q.2).card = k) ≤
      m * #(𝒦_out.filter fun f₂ ↦ (agreeSet f₁ f₂).card = k) := by
    refine (Finset.card_le_card
      (t := (Finset.univ : Finset ↥M.edgeFinset) ×ˢ
        (𝒦_out.filter fun f₂ ↦ (agreeSet f₁ f₂).card = k))
      fun q hq ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).2,
          (Finset.mem_filter.mp hq).2⟩⟩).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, hM_card]
  have hcard_qr : (#(ℱ_diff.filter fun q ↦ (agreeSet f₁ q.2).card = k) : ℝ) ≤
      (m : ℝ) * ((r : ℝ) ^ k * (N : ℝ) * ((2 * (r : ℝ)) / (n : ℝ)) ^ k) := by
    refine ((Nat.cast_le (α := ℝ)).mpr hcard_q).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left
      (matching_agree_cnt_le (by omega) hn hparts_card hparts_bal hP hN f₁ k)
      (Nat.cast_nonneg m)
  have hch_le : k.choose 2 ≤ 2 * c_K := by
    have h1 := Nat.choose_le_choose 2 (by omega : k ≤ r + 1)
    have h6 : 6 ≤ (r + 1).choose 2 :=
      (by decide : 6 ≤ (3 + 1 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
    dsimp only [c_K]; omega
  have hpow_eq : (1 / 2 : ℝ) ^ (2 * c_K - k.choose 2) =
      ((1 / 2 : ℝ) ^ c_K) ^ 2 * (2 : ℝ) ^ (k.choose 2) := by
    rw [half_pow_sub hch_le, pow_mul, ← pow_mul]; ring_nf
  calc (#(ℱ_diff.filter fun q ↦ (agreeSet f₁ q.2).card = k) : ℝ) *
        (1 / 2 : ℝ) ^ (2 * c_K - k.choose 2)
      ≤ ((m : ℝ) * ((r : ℝ) ^ k * (N : ℝ) * ((2 * (r : ℝ)) / (n : ℝ)) ^ k)) *
          (((1 / 2 : ℝ) ^ c_K) ^ 2 * (2 : ℝ) ^ (k.choose 2)) := by
        rw [← hpow_eq]; exact mul_le_mul_of_nonneg_right hcard_qr (by positivity)
    _ = (N : ℝ) * ((1 / 2 : ℝ) ^ c_K) ^ 2 * ((m : ℝ) *
          (((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ (k.choose 2))) := by
        rw [show ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k =
          (r : ℝ) ^ k * ((2 * (r : ℝ)) / (n : ℝ)) ^ k by rw [← mul_pow]; ring_nf]; ring

private lemma matching_delta_le {n r m : ℕ} (hr : 3 ≤ r) (hn : r ^ 2 * 2 ^ (r + 3) ≤ n)
    (hm_pos : 0 < m) (h2mn : 2 * m ≤ n)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hparts_bal : ∀ Q ∈ parts, (n : ℝ) / (2 * (r : ℝ)) ≤ Q.card)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj] (hM_card : M.edgeFinset.card = m)
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P) (hM_deg : ∀ u, M.degree u ≤ 1) :
    2 * matchingDelta parts P M ≤
      (matchingMean parts P M) ^ 2 * (258 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ))) := by
  let OtherParts := {Q : Finset (Fin n) // Q ∈ parts.erase P}
  let 𝒦 := (Finset.univ : Finset ↥M.edgeFinset) ×ˢ Fintype.piFinset (fun Q : OtherParts ↦ Q.1)
  let N : ℕ := ∏ Q : OtherParts, Q.1.card
  let c_K : ℕ := (r + 1).choose 2 - 1
  let μ := matchingMean parts P M
  have h𝒦_card : 𝒦.card = m * N := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, hM_card, Fintype.card_piFinset]
  have hμ_eq : μ = (m : ℝ) * (N : ℝ) * (1 / 2 : ℝ) ^ c_K :=
    matching_mu_eq hparts_card hparts_disj hP M hM_card hM_in_P
  let S_a : ℝ := ∑ k ∈ Finset.Icc 1 (r - 2),
    ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ ((k + 2).choose 2 - 1)
  let S_b : ℝ := ∑ k ∈ Finset.Icc 2 (r - 1),
    ((2 * (r : ℝ) ^ 2) / (n : ℝ)) ^ k * (2 : ℝ) ^ (k.choose 2)
  have hfiber_p : ∀ p ∈ 𝒦,
      (∑ q ∈ 𝒦.filter (fun q ↦ q ≠ p ∧
          ¬ Disjoint (matchingB parts P M p) (matchingB parts P M q)),
        (1 / 2 : ℝ) ^ #(matchingB parts P M p ∪ matchingB parts P M q)) ≤
        (N : ℝ) * ((1 / 2 : ℝ) ^ c_K) ^ 2 * (S_a + (m : ℝ) * S_b) := by
    rintro ⟨e₁, f₁⟩ hp
    have hf₁ : f₁ ∈ Fintype.piFinset (fun Q : OtherParts ↦ Q.1) := (Finset.mem_product.mp hp).2
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun q ↦ q.1 = e₁)]
    have hs :=
      matching_same_edge_le hr hn hparts_card hparts_disj hparts_bal hP M hM_in_P rfl e₁ hf₁
    have hd := matching_diff_edge_le hr hn hparts_card hparts_disj hparts_bal hP M hM_card hM_in_P
      hM_deg rfl e₁ hf₁
    linarith [add_le_add hs hd]
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  calc 2 * matchingDelta parts P M
      = ∑ p ∈ 𝒦, ∑ q ∈ 𝒦.filter (fun q ↦ q ≠ p ∧
            ¬ Disjoint (matchingB parts P M p) (matchingB parts P M q)),
          (1 / 2 : ℝ) ^ #(matchingB parts P M p ∪ matchingB parts P M q) :=
        mul_div_cancel₀ _ two_ne_zero
    _ ≤ ∑ _ ∈ 𝒦, (N : ℝ) * ((1 / 2 : ℝ) ^ c_K) ^ 2 * (S_a + (m : ℝ) * S_b) :=
        Finset.sum_le_sum hfiber_p
    _ = ((m : ℝ) * (N : ℝ) * (1 / 2 : ℝ) ^ c_K) ^ 2 * ((1 / (m : ℝ)) * S_a + S_b) := by
        rw [Finset.sum_const, h𝒦_card, nsmul_eq_mul, Nat.cast_mul]; field_simp [hm_rpos.ne']
    _ ≤ μ ^ 2 * (258 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ))) := by
        rw [hμ_eq]
        exact mul_le_mul_of_nonneg_left (matching_S_comb_le hr hn hm_pos h2mn) (by positivity)

/-- **Monochromatic matching upper bound** (Lemma 6.9): for a balanced
pairwise disjoint family `parts` of `r` subsets of `Fin n` (`|Q| ≥ n / (2 r)` for all
`Q ∈ parts`), `P ∈ parts`, a matching `M` of `m` edges inside `P`, and `r ^ 2 * 2 ^ (r + 3) ≤ n`,
at most `2 ^ (e(K_parts) - m * n / (2^10 * r^4))` subgraphs `G ≤ K_parts` make `G ⊔ M`
`K_{r+1}`-free. -/
theorem lemma_Kr_free_matching {n r m : ℕ} (hn : r ^ 2 * 2 ^ (r + 3) ≤ n)
    {parts : Finset (Finset (Fin n))} (hparts_card : parts.card = r)
    (hparts_disj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hparts_bal : ∀ Q ∈ parts, (n : ℝ) / (2 * (r : ℝ)) ≤ Q.card)
    {P : Finset (Fin n)} (hP : P ∈ parts)
    (M : SimpleGraph (Fin n)) [DecidableRel M.Adj]
    (hM_card : M.edgeFinset.card = m)
    (hM_in_P : ∀ u v, M.Adj u v → u ∈ P ∧ v ∈ P)
    (hM_deg : ∀ u, M.degree u ≤ 1) :
    ((krFreeMatchingGraphs r parts M).card : ℝ) ≤
      (2 : ℝ) ^ (((completePartiteGraph parts).edgeFinset.card : ℝ) -
        (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4)) := by
  classical
  let K := completePartiteGraph parts
  let 𝒢 := krFreeMatchingGraphs r parts M
  have hr1 : 1 ≤ r := by
    rw [← hparts_card]
    exact Finset.card_pos.mpr ⟨P, hP⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hle : 𝒢.card ≤ 2 ^ K.edgeFinset.card :=
      (Finset.card_le_card_of_injOn (fun G : SimpleGraph (Fin n) ↦ G.edgeFinset)
        (fun G hG ↦ Finset.mem_powerset.mpr
          (edgeFinset_mono (mem_krFreeMatchingGraphs_iff.mp hG).1))
        (fun _ _ _ _ heq ↦ SimpleGraph.edgeFinset_inj.mp heq)).trans (by rw [Finset.card_powerset])
    simpa [𝒢, K, Real.rpow_natCast] using (Nat.cast_le (α := ℝ)).mpr hle
  rcases eq_or_lt_of_le hr1 with rfl | hr
  · obtain ⟨e, he⟩ := Finset.card_pos.mp (hM_card ▸ hm_pos)
    induction e using Sym2.ind with | _ u v =>
    have hadj : M.Adj u v := M.mem_edgeFinset.mp he
    have hemp : krFreeMatchingGraphs 1 parts M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro G hG
      refine (mem_krFreeMatchingGraphs_iff.mp hG).2 {u, v}
        ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair hadj.ne⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
      · exact absurd rfl hxy
      · exact Or.inr hadj
      · exact Or.inr hadj.symm
      · exact absurd rfl hxy
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have h2mn : 2 * m ≤ n := by
    have h1 := matching_card_le_half_verts M hM_in_P hM_deg
    have h2 : P.card ≤ n := by simpa using Finset.card_le_univ P
    omega
  let Ω := ↥K.edgeFinset
  let OtherParts := {Q : Finset (Fin n) // Q ∈ parts.erase P}
  let 𝒦 := (Finset.univ : Finset ↥M.edgeFinset) ×ˢ Fintype.piFinset (fun Q : OtherParts ↦ Q.1)
  let N : ℕ := ∏ Q : OtherParts, Q.1.card
  let B := matchingB parts P M
  let toSub : SimpleGraph (Fin n) → Finset Ω := fun G ↦
    Finset.univ.filter fun x : Ω ↦ x.1 ∈ G.edgeSet
  have hOther_card : Fintype.card OtherParts = r - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hP, hparts_card]
  have hN_lower : ((n : ℝ) / (2 * (r : ℝ))) ^ (r - 1) ≤ (N : ℝ) := by
    rw [← hOther_card, ← Finset.card_univ, ← Finset.prod_const]
    dsimp only [N]
    push_cast
    gcongr with Q _
    exact hparts_bal Q.1 (Finset.mem_erase.mp Q.2).2
  have hdisj_sub : Pairwise fun Q₁ Q₂ : OtherParts ↦ Disjoint Q₁.1 Q₂.1 := fun Q₁ Q₂ hne ↦
    hparts_disj (Finset.mem_erase.mp Q₁.2).2 (Finset.mem_erase.mp Q₂.2).2
      (fun h ↦ hne (Subtype.ext h))
  have hto_avoid : ∀ G ∈ 𝒢, ∀ p ∈ 𝒦, ¬ B p ⊆ toSub G := fun G hG ⟨e, f⟩ hp hBR ↦ by
    have hf := (Finset.mem_product.mp hp).2
    have hV_card : (e.1.toFinset ∪ Finset.univ.image f).card = r + 1 := by
      rw [Finset.card_union_of_disjoint (matching_disj_ef hparts_disj hP M hM_in_P e hf),
        M.card_toFinset_mem_edgeFinset e,
        Finset.card_image_of_injective _ (inj_of_mem_piFinset hdisj_sub (fun _ ↦ Subset.rfl) hf),
        Finset.card_univ, hOther_card]; omega
    refine (mem_krFreeMatchingGraphs_iff.mp hG).2 (e.1.toFinset ∪ Finset.univ.image f)
      ⟨fun u hu w hw huw ↦ ?_, hV_card⟩
    by_cases heq : s(u, w) = e.1
    · right; exact M.mem_edgeFinset.mp (heq ▸ e.2)
    · have hxK := matching_edge_mem_K hparts_disj hP (matching_edge_in_P M hM_in_P e)
        (M.not_isDiag_of_mem_edgeFinset e.2) f hf hu hw huw heq
      have hxB : (⟨s(u, w), hxK⟩ : Ω) ∈ B (e, f) := by
        dsimp only [B, matchingB]
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [Sym2.toFinset_mk_eq]; intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact Or.inl (Finset.mem_filter.mp (hBR hxB)).2
  have hto_inj := subgraph_toSub_injOn K K.edgeFinset ∅
    (fun _ h ↦ Finset.mem_union_right _ h) 𝒢
    (fun _ hG ↦ (mem_krFreeMatchingGraphs_iff.mp hG).1)
    (fun _ _ _ _ _ he ↦ absurd he (Finset.notMem_empty _))
    toSub
    (fun _ _ e ↦ by simp [toSub])
  let μ : ℝ := matchingMean parts P M
  let Δ : ℝ := matchingDelta parts P M
  have hμ_eq : μ = (m : ℝ) * (N : ℝ) * (1 / 2 : ℝ) ^ ((r + 1).choose 2 - 1) :=
    matching_mu_eq hparts_card hparts_disj hP M hM_card hM_in_P
  have hr2 : 2 ≤ r := hr
  have hlin : (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4) ≤ μ / 2 := by
    have h1 :
        (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4) ≤ (m : ℝ) * (n : ℝ) / (16 * (r : ℝ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h1r : (1 : ℝ) ≤ (r : ℝ) ^ 3 :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r) : (1 : ℝ) ≤ (r : ℝ))
      nlinarith
    exact h1.trans ((matching_mu_half_ge hr2 hn hN_lower).trans_eq (by rw [hμ_eq]))
  have h2Δ : 2 * Δ = ∑ p ∈ 𝒦, ∑ q ∈ 𝒦.filter (fun q ↦ q ≠ p ∧ ¬ Disjoint (B p) (B q)),
      (1 / 2 : ℝ) ^ #(B p ∪ B q) := by
    dsimp only [Δ, matchingDelta]
    exact mul_div_cancel₀ _ two_ne_zero
  have hres : (𝒢.card : ℝ) ≤
      (2 : ℝ) ^ ((Fintype.card Ω : ℝ) - (m : ℝ) * (n : ℝ) / (2 ^ 10 * (r : ℝ) ^ 4)) := by
    rcases eq_or_lt_of_le hr2 with rfl | hr3
    · have hΔ0 : Δ = 0 := by
        have hzero : ∀ p ∈ 𝒦, ∀ q ∈ 𝒦.filter (fun q ↦ q ≠ p ∧ ¬ Disjoint (B p) (B q)),
            False := fun ⟨e₁, f₁⟩ hp ⟨e₂, f₂⟩ hq ↦ by
          have hqm := Finset.mem_filter.mp hq
          have hf₁ : f₁ ∈ Fintype.piFinset (fun Q : OtherParts ↦ Q.1) :=
            (Finset.mem_product.mp hp).2
          have hf₂ : f₂ ∈ Fintype.piFinset (fun Q : OtherParts ↦ Q.1) :=
            (Finset.mem_product.mp hqm.1).2
          have hle1 : (agreeSet f₁ f₂).card ≤ 1 := by
            have h := Finset.card_le_univ (agreeSet f₁ f₂); rwa [hOther_card] at h
          have hpos : 0 < #(B (e₁, f₁) ∩ B (e₂, f₂)) := by
            rw [Finset.card_pos, ← Finset.not_disjoint_iff_nonempty_inter]; exact hqm.2.2
          by_cases he : e₁ = e₂
          · subst he; rw [matching_B_inter_eq_e hparts_disj hP M hM_in_P e₁ hf₁ hf₂] at hpos
            have h0 : (agreeSet f₁ f₂).card = 0 := by
              by_contra hne0
              exact hqm.2.1
                (Prod.ext rfl
                  (agreeSet_eq_univ_of_card_eq (f := f₁) (g := f₂)
                    (by rw [hOther_card]; omega)).symm)
            rw [h0, show (0 + 2 : ℕ).choose 2 - 1 = 0 by decide] at hpos; omega
          · rw [matching_B_inter_ne_e hparts_disj hP M hM_in_P hM_deg he hf₁ hf₂] at hpos
            rw [Nat.choose_eq_zero_of_lt (by omega)] at hpos; omega
        have h2Δ0 : 2 * Δ = 0 := by
          rw [h2Δ]
          exact Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ (hzero p hp q hq).elim
        linarith
      exact card_le_two_rpow_of_janson_zero 𝒢 𝒦 B toSub hto_avoid hto_inj
        (by positivity) (rfl : μ = _) h2Δ hΔ0 hlin
    · have hΔ_pos : 0 < Δ := matching_delta_pos hr3 hn hm_pos hparts_card hparts_disj hparts_bal
        hP M hM_card hM_in_P
      have hΔ_bound : 2 * Δ ≤ μ ^ 2 * (258 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ))) :=
        matching_delta_le hr3 hn hm_pos h2mn hparts_card hparts_disj hparts_bal hP M hM_card
          hM_in_P hM_deg
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hn_rpos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < r ^ 2 * 2 ^ (r + 3) := Nat.mul_pos (pow_pos (by omega) 2) (by positivity)
        exact_mod_cast this.trans_le hn
      have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hquad := janson_min_quad_bound hΔ_pos
        (by positivity : 0 < 258 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ))) hlin hΔ_bound (by
          rw [show (2 * (258 * (r : ℝ) ^ 4 / ((m : ℝ) * (n : ℝ))))⁻¹ =
            (m : ℝ) * (n : ℝ) / (516 * (r : ℝ) ^ 4) by
              field_simp [hm_rpos.ne', hn_rpos.ne', hr_rpos.ne']; ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
      exact card_le_two_rpow_of_janson_pos 𝒢 𝒦 B toSub hto_avoid hto_inj
        (by positivity) (rfl : μ = _) h2Δ hΔ_pos hquad
  rwa [Fintype.card_coe K.edgeFinset] at hres

end LargeMatching

/-! ### 2. Degree-or-Matching Dichotomy -/

section DegreeOrMatching

/-- Every finite simple graph `H` with `D ≥ 1` has either a vertex of degree at least `D` or a
matching `M ≤ H` with `H.edgeFinset.card ≤ D * M.edgeFinset.card`. -/
theorem exists_maxDegree_ge_or_matching_ge {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ} (hD : 1 ≤ D) :
    (∃ v : V, D ≤ H.degree v) ∨
      ∃ (M : SimpleGraph V) (_ : DecidableRel M.Adj),
        M ≤ H ∧ (∀ u : V, M.degree u ≤ 1) ∧ H.edgeFinset.card ≤ D * M.edgeFinset.card := by
  classical
  by_cases hdeg : ∃ v : V, D ≤ H.degree v
  · exact Or.inl hdeg
  · right; push Not at hdeg
    have hcol : H.lineGraph.Colorable D := by
      have h := H.colorable_lineGraph_add_one_of_forall_degree_le (D - 1)
        (fun v ↦ Nat.le_sub_one_of_lt (hdeg v))
      rwa [Nat.sub_add_cancel hD] at h
    obtain ⟨c, hc⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
    let E_col : Fin D → Finset (Sym2 V) := fun i ↦
      H.edgeFinset.filter fun e ↦ ∃ he : e ∈ H.edgeSet, c ⟨e, he⟩ = i
    have hcard_sum : H.edgeFinset.card = ∑ i : Fin D, (E_col i).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun e ↦ if he : e ∈ H.edgeSet then c ⟨e, he⟩ else ⟨0, hD⟩)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; ext e; simp only [E_col, Finset.mem_filter]
      exact ⟨fun ⟨he, hval⟩ ↦ ⟨he, H.mem_edgeFinset.mp he,
          by simpa [H.mem_edgeFinset.mp he] using hval⟩,
        fun ⟨he, he_set, hval⟩ ↦ ⟨he, by simp [he_set, hval]⟩⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin D ↦ (E_col i).card) ⟨⟨0, hD⟩, Finset.mem_univ _⟩
    let M : SimpleGraph V := SimpleGraph.fromEdgeSet (E_col i₀ : Set (Sym2 V))
    have hM_le : M ≤ H := by
      rw [SimpleGraph.fromEdgeSet_le]
      exact fun e he ↦ H.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he.1)).1
    have hM_edge : M.edgeFinset = E_col i₀ := by
      ext e
      simp only [M, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe]
      exact ⟨fun h ↦ h.1,
        fun h ↦ ⟨h, H.not_isDiag_of_mem_edgeFinset (Finset.mem_filter.mp h).1⟩⟩
    have hM_deg : ∀ u : V, M.degree u ≤ 1 := fun u ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      obtain ⟨_, h1, hc1⟩ := Finset.mem_filter.mp
        (hM_edge ▸ (M.mem_edgeFinset.mpr hw₁) : s(u, w₁) ∈ E_col i₀)
      obtain ⟨_, h2, hc2⟩ := Finset.mem_filter.mp
        (hM_edge ▸ (M.mem_edgeFinset.mpr hw₂) : s(u, w₂) ∈ E_col i₀)
      exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc) u w₁ w₂ h1 h2
        (hc1.trans hc2.symm)
    have hcard_le : H.edgeFinset.card ≤ D * M.edgeFinset.card := by
      rw [hcard_sum, hM_edge]
      calc ∑ i : Fin D, (E_col i).card ≤ ∑ _ : Fin D, (E_col i₀).card :=
            Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
        _ = D * (E_col i₀).card := by simp
    refine ⟨M, inferInstance, hM_le, hM_deg, ?_⟩
    convert hcard_le

end DegreeOrMatching

end Papers.arxiv_1910_09208
