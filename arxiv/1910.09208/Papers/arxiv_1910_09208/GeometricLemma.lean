module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1910_09208.DegreeMeasure

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Hypergraph Pruning and the Convex Geometry Lemma

This module formalizes Sections 4.4 and 4.7 of Balogh and Samotij, *An efficient container lemma*
(`arXiv:1910.09208v2`):

1. **Hypergraph pruning (Section 4.4)**:
   - Maximum-degree pruning (Lemma 4.5): removing high-degree vertices yields a
     large subhypergraph whose maximum `1`-degree is bounded by `R * Del_1(H)`.
   - Minimum-degree pruning (Fact 4.6): iteratively deleting low-degree
     vertices yields a large subhypergraph whose nonzero vertex degrees are at least
     `β * e(H) / |V|`.
2. **Convex geometry lemma and hypergraph specialization (Section 4.7)**:
   - Abstract Euclidean squared-norm change lemma (Lemma 4.12 /
     eq. (11)) in both division-free (`lemma_geometry_mul`) and exact
     ratio (`lemma_geometry`) forms.
   - Hypergraph link-addition proposition (Proposition 4.11 /
     eq. (9)) in both division-free (`prop_geometry_hypergraph_mul`)
     and exact ratio (`prop_geometry_hypergraph`) forms.

## Main declarations

- `Papers.arxiv_1910_09208.lemma_delta_del`: maximum-degree pruning
  (Lemma 4.5).
- `Papers.arxiv_1910_09208.fact_min_avg_degree`: minimum-degree pruning
  (Fact 4.6).
- `Papers.arxiv_1910_09208.lemma_geometry_mul`,
  `Papers.arxiv_1910_09208.lemma_geometry`: convex geometry lemma (Lemma 4.12).
- `Papers.arxiv_1910_09208.prop_geometry_hypergraph_mul`,
  `Papers.arxiv_1910_09208.prop_geometry_hypergraph`: hypergraph geometric proposition
  (Proposition 4.11).

## Source correspondence

- Lemma 4.5 → `lemma_delta_del`
- Fact 4.6 → `fact_min_avg_degree`
- Lemma 4.12 / eq. (11) →
  `lemma_geometry`, `lemma_geometry_mul`
- Proposition 4.11 / eq. (9) →
  `prop_geometry_hypergraph`, `prop_geometry_hypergraph_mul`

-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open Finset

/-! ### Pruning hypergraphs (Section 4.4) -/

section Pruning

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum-degree pruning lemma (Lemma 4.5): for nonempty `r`-uniform `H`
(`1 ≤ r`) and `R ≥ r`, there exists `H' ≤ H` with `e(H') > (1 - r / R) * e(H)` and
`Δ_1(H') ≤ R * Del_1(H)`. -/
theorem lemma_delta_del {H : UniformMultiHypergraph r V} (hH : H.IsNonempty) (hr : 1 ≤ r)
    {R : ℝ} (hR : (r : ℝ) ≤ R) :
    ∃ H' : UniformMultiHypergraph r V, H' ≤ H ∧
      (1 - (r : ℝ) / R) * (H.numEdges : ℝ) < (H'.numEdges : ℝ) ∧
      (H'.maxDeg 1 : ℝ) ≤ R * H.hatDelta 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le hr_pos hR
  have he_pos : (0 : ℝ) < (H.numEdges : ℝ) := H.numEdges_cast_pos hH
  have hnorm_pos : (0 : ℝ) < H.degMeasureNormSq 1 := by
    have hlow := (fact_codegree_measure_norm_bounds hH hr).1
    have hpos2 : (0 : ℝ) < 1 / ((r.choose 1 : ℝ) * (H.numEdges : ℝ)) := by
      rw [Nat.choose_one_right]
      exact div_pos one_pos (mul_pos hr_pos he_pos)
    exact lt_of_lt_of_le (lt_of_lt_of_le hpos2 (le_max_right _ _)) hlow
  let X : Finset V := Finset.univ.filter (fun v ↦ R * H.hatDelta 1 < (H.vdeg v : ℝ))
  refine ⟨H.deleteVerts X, H.deleteVerts_le X, ?_, ?_⟩
  · have hsum_lt : ∑ v ∈ X, (H.vdeg v : ℝ) < ((r : ℝ) / R) * (H.numEdges : ℝ) := by
      by_cases hX : X.Nonempty
      · have hhat1 : H.hatDelta 1 = (r : ℝ) * (H.numEdges : ℝ) * H.degMeasureNormSq 1 := by
          simp [UniformMultiHypergraph.hatDelta_def]
        have hstrict : ∑ v ∈ X, (R * H.degMeasureNormSq 1) * H.degMeasure1 v <
            ∑ v ∈ X, (H.degMeasure1 v) ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty hX fun v hv ↦ ?_
          have hvX : R * H.hatDelta 1 < (H.vdeg v : ℝ) := (Finset.mem_filter.mp hv).2
          have hvpos : (0 : ℝ) < (H.vdeg v : ℝ) :=
            lt_of_le_of_lt (mul_nonneg (le_of_lt hR_pos) (H.hatDelta_nonneg 1)) hvX
          have hsig_pos : 0 < H.degMeasure1 v := by
            rw [H.degMeasure1_eq v]
            exact div_pos hvpos (mul_pos hr_pos he_pos)
          have hgt : R * H.degMeasureNormSq 1 < H.degMeasure1 v := by
            rw [H.degMeasure1_eq v, lt_div_iff₀ (mul_pos hr_pos he_pos)]
            rw [hhat1] at hvX
            linarith
          rw [sq]
          exact mul_lt_mul_of_pos_right hgt hsig_pos
        have hle_norm : ∑ v ∈ X, (H.degMeasure1 v) ^ 2 ≤ H.degMeasureNormSq 1 := by
          rw [H.degMeasureNormSq_one_eq_sum_univ]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
            (fun _ _ _ ↦ sq_nonneg _)
        have h1 : (R * H.degMeasureNormSq 1) * (∑ v ∈ X, H.degMeasure1 v) <
            H.degMeasureNormSq 1 := by
          rw [Finset.mul_sum]
          exact lt_of_lt_of_le hstrict hle_norm
        have h2 : R * (∑ v ∈ X, H.degMeasure1 v) < 1 := by
          have : (R * (∑ v ∈ X, H.degMeasure1 v)) * H.degMeasureNormSq 1 <
              1 * H.degMeasureNormSq 1 := by linarith
          exact lt_of_mul_lt_mul_right this (le_of_lt hnorm_pos)
        have hsum_sig : ∑ v ∈ X, H.degMeasure1 v =
            (∑ v ∈ X, (H.vdeg v : ℝ)) / ((r : ℝ) * (H.numEdges : ℝ)) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ ↦ H.degMeasure1_eq v
        rw [hsum_sig] at h2
        have h3 : R * (∑ v ∈ X, (H.vdeg v : ℝ)) < (r : ℝ) * (H.numEdges : ℝ) := by
          have := (mul_div_assoc R _ _).symm ▸ h2
          rwa [div_lt_one (mul_pos hr_pos he_pos)] at this
        rw [div_mul_eq_mul_div, lt_div_iff₀ hR_pos]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hX
        rw [hX, Finset.sum_empty]
        exact mul_pos (div_pos hr_pos hR_pos) he_pos
    have hnat : (H.numEdges : ℝ) ≤ ((H.deleteVerts X).numEdges : ℝ) + ∑ v ∈ X, (H.vdeg v : ℝ) := by
      exact_mod_cast H.numEdges_sub_deleteVerts_le_sum_vdeg X
    linarith
  · have hall : ∀ v : V, ((H.deleteVerts X).vdeg v : ℝ) ≤ R * H.hatDelta 1 := by
      intro v
      by_cases hv : v ∈ X
      · rw [H.deleteVerts_vdeg_eq_zero hv, Nat.cast_zero]
        exact mul_nonneg (le_of_lt hR_pos) (H.hatDelta_nonneg 1)
      · have hle1 : ((H.deleteVerts X).vdeg v : ℝ) ≤ (H.vdeg v : ℝ) :=
          Nat.cast_le.mpr (UniformMultiHypergraph.vdeg_mono (H.deleteVerts_le X) v)
        have hle2 : (H.vdeg v : ℝ) ≤ R * H.hatDelta 1 := by
          by_contra hgt
          push Not at hgt
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hgt⟩)
        exact le_trans hle1 hle2
    have hle_floor : (H.deleteVerts X).maxDeg 1 ≤ Nat.floor (R * H.hatDelta 1) := by
      rw [UniformMultiHypergraph.maxDeg_one_le_iff]
      exact fun v ↦ Nat.le_floor (hall v)
    exact (Nat.cast_le.mpr hle_floor).trans
      (Nat.floor_le (mul_nonneg (le_of_lt hR_pos) (H.hatDelta_nonneg 1)))

/-- Helper induction for `fact_min_avg_degree`: iteratively delete any vertex in `S` with
positive degree `< c`, losing at most `|S| * c` edges in total. -/
private lemma min_avg_degree_aux (c : ℝ) (hc : 0 ≤ c) :
    ∀ (n : ℕ) (S : Finset V) (K : UniformMultiHypergraph r V),
      S.card = n →
      (∀ v ∉ S, K.vdeg v = 0) →
      ∃ K' : UniformMultiHypergraph r V, K' ≤ K ∧
        (K.numEdges : ℝ) - (K'.numEdges : ℝ) ≤ (S.card : ℝ) * c ∧
        (∀ v : V, K'.vdeg v = 0 ∨ c ≤ (K'.vdeg v : ℝ))
  | 0, S, K, hS, hzero => by
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    exact ⟨K, le_rfl, by simp [hSe], fun v ↦ Or.inl (hzero v (by simp [hSe]))⟩
  | n + 1, S, K, hS, hzero => by
    by_cases hex : ∃ v ∈ S, 0 < K.vdeg v ∧ (K.vdeg v : ℝ) < c
    · rcases hex with ⟨v, hvS, _, hvc⟩
      have hcard : (S.erase v).card = n := by
        rw [Finset.card_erase_of_mem hvS, hS]
        omega
      have hzero' : ∀ u ∉ S.erase v, (K.deleteVert v).vdeg u = 0 := by
        intro u hu
        by_cases huv : u = v
        · subst huv
          exact K.deleteVert_vdeg_self u
        · have huS : u ∉ S := fun h ↦ hu (Finset.mem_erase.mpr ⟨huv, h⟩)
          have hle := UniformMultiHypergraph.vdeg_mono (K.deleteVert_le v) u
          have := hzero u huS
          omega
      rcases min_avg_degree_aux c hc n (S.erase v) (K.deleteVert v) hcard hzero' with
        ⟨K', hK'le, hloss, hdeg⟩
      refine ⟨K', hK'le.trans (K.deleteVert_le v), ?_, hdeg⟩
      have hstep : ((K.deleteVert v).numEdges : ℝ) + (K.vdeg v : ℝ) = (K.numEdges : ℝ) := by
        exact_mod_cast K.numEdges_deleteVert v
      have hcardR : (S.card : ℝ) = ((S.erase v).card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_erase_add_one hvS).symm
      rw [hcardR]
      linarith
    · push Not at hex
      refine ⟨K, le_rfl, by rw [sub_self]; exact mul_nonneg (Nat.cast_nonneg _) hc, fun v ↦ ?_⟩
      by_cases hvS : v ∈ S
      · by_cases hv0 : K.vdeg v = 0
        · exact Or.inl hv0
        · exact Or.inr (hex v hvS (Nat.pos_of_ne_zero hv0))
      · exact Or.inl (hzero v hvS)

/-- Minimum-degree pruning lemma (Fact 4.6): for nonempty `r`-uniform `H` and
`β > 0`, there exists `H' ≤ H` with `e(H') ≥ (1 - β) e(H)` and every vertex `v` satisfies either
`deg_{H'} v = 0` or `deg_{H'} v ≥ β * e(H) / |V|`. -/
theorem fact_min_avg_degree {H : UniformMultiHypergraph r V} (hH : H.IsNonempty) (hr : 1 ≤ r)
    {β : ℝ} (hβ : 0 < β) :
    ∃ H' : UniformMultiHypergraph r V, H' ≤ H ∧
      (1 - β) * (H.numEdges : ℝ) ≤ (H'.numEdges : ℝ) ∧
      ∀ v : V, H'.vdeg v = 0 ∨ β * (H.numEdges : ℝ) / (Fintype.card V : ℝ) ≤ (H'.vdeg v : ℝ) := by
  have hV_pos : 0 < Fintype.card V := by
    by_contra h0
    have hV0 : Fintype.card V = 0 := Nat.eq_zero_of_not_pos h0
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    have hsum := H.sum_vdeg
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hpos : 0 < r * H.numEdges := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) hH
    omega
  have hV_posR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV_pos
  set c : ℝ := β * (H.numEdges : ℝ) / (Fintype.card V : ℝ)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (le_of_lt hβ) (Nat.cast_nonneg _)) (le_of_lt hV_posR)
  rcases min_avg_degree_aux c hc (Fintype.card V) Finset.univ H Finset.card_univ
      (fun v hv ↦ absurd (Finset.mem_univ v) hv) with ⟨H', hle, hloss, hdeg⟩
  refine ⟨H', hle, ?_, hdeg⟩
  rw [Finset.card_univ] at hloss
  have hmul : (Fintype.card V : ℝ) * c = β * (H.numEdges : ℝ) :=
    mul_div_cancel₀ _ (ne_of_gt hV_posR)
  rw [hmul] at hloss
  linarith

end Pruning

/-! ### Convex geometry lemma and hypergraph specialization (Section 4.7) -/

section Geometry

/-- Division-free form of the convex geometry lemma (Lemma 4.12). For nonnegative
vectors `ν i, μ : ι → ℝ`, convex weights `λ : κ → ℝ` summing to `1`, and `0 < xs i ≤ x`, there
exists `i` with `0 < λ i` whose convex update `μ_i = (1 - xs i * λ i) μ + (xs i * λ i) ν_i`
satisfies the Euclidean squared-norm bound. -/
theorem lemma_geometry_mul {κ ι : Type*} [Fintype κ] [Fintype ι]
    (ν : κ → ι → ℝ) (hν : ∀ i j, 0 ≤ ν i j)
    (lam : κ → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : κ, lam i = 1)
    (μ : ι → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    {x : ℝ} (xs : κ → ℝ) (hxs_pos : ∀ i, 0 < xs i) (hxs_le : ∀ i, xs i ≤ x) :
    ∃ i : κ, 0 < lam i ∧
      let νbar : ι → ℝ := fun j ↦ ∑ k : κ, lam k * ν k j
      let μi : ι → ℝ := fun j ↦ (1 - xs i * lam i) * μ j + (xs i * lam i) * ν i j
      ∑ j : ι, (μi j) ^ 2 ≤ ∑ j : ι, (μ j) ^ 2 + lam i * xs i *
        (2 * (Real.sqrt (∑ j : ι, (νbar j) ^ 2) * Real.sqrt (∑ j : ι, (μ j) ^ 2) -
            ∑ j : ι, (μ j) ^ 2) +
          x * ((∑ k : κ, (lam k) ^ 2) * (∑ j : ι, (μ j) ^ 2) +
            ∑ k : κ, (lam k) ^ 2 * ∑ j : ι, (ν k j) ^ 2)) := by
  let νbar : ι → ℝ := fun j ↦ ∑ k : κ, lam k * ν k j
  let μ' : κ → ι → ℝ := fun i j ↦ (1 - xs i * lam i) * μ j + (xs i * lam i) * ν i j
  let normμ2 : ℝ := ∑ j : ι, (μ j) ^ 2
  let normνbar2 : ℝ := ∑ j : ι, (νbar j) ^ 2
  let rhs : ℝ := 2 * (Real.sqrt normνbar2 * Real.sqrt normμ2 - normμ2) +
      x * ((∑ k : κ, (lam k) ^ 2) * normμ2 + ∑ k : κ, (lam k) ^ 2 * ∑ j : ι, (ν k j) ^ 2)
  have hstep : ∀ i : κ, (∑ j : ι, (μ' i j) ^ 2 - normμ2) / xs i ≤
      2 * lam i * (∑ j : ι, (ν i j - μ j) * μ j) +
      x * ((lam i) ^ 2 * normμ2 + (lam i) ^ 2 * ∑ j : ι, (ν i j) ^ 2) := by
    intro i
    have hexpand : ∑ j : ι, (μ' i j) ^ 2 - normμ2 =
        2 * xs i * lam i * (∑ j : ι, (ν i j - μ j) * μ j) +
        (xs i) ^ 2 * (lam i) ^ 2 * (∑ j : ι, (ν i j - μ j) ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [μ']; ring
    have hdiff_le : ∑ j : ι, (ν i j - μ j) ^ 2 ≤ normμ2 + ∑ j : ι, (ν i j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hprod : 0 ≤ ν i j * μ j := mul_nonneg (hν i j) (hμ j)
      nlinarith
    have hxs_i : 0 < xs i := hxs_pos i
    rw [hexpand, div_le_iff₀ hxs_i]
    have h1 : (xs i) ^ 2 * (lam i) ^ 2 * (∑ j : ι, (ν i j - μ j) ^ 2) ≤
        (xs i) ^ 2 * (lam i) ^ 2 * (normμ2 + ∑ j : ι, (ν i j) ^ 2) :=
      mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    have h2 : (xs i) ^ 2 * (lam i) ^ 2 * (normμ2 + ∑ j : ι, (ν i j) ^ 2) ≤
        x * xs i * (lam i) ^ 2 * (normμ2 + ∑ j : ι, (ν i j) ^ 2) := by
      have hnn : 0 ≤ xs i * (lam i) ^ 2 * (normμ2 + ∑ j : ι, (ν i j) ^ 2) :=
        mul_nonneg (by positivity)
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have := mul_le_mul_of_nonneg_right (hxs_le i) hnn
      linarith
    linarith
  have hsum_step : ∑ i : κ, (∑ j : ι, (μ' i j) ^ 2 - normμ2) / xs i ≤ rhs := by
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
    have hlin : ∑ i : κ, 2 * lam i * (∑ j : ι, (ν i j - μ j) * μ j) =
        2 * (∑ j : ι, νbar j * μ j - normμ2) := by
      have hswap : ∑ i : κ, lam i * (∑ j : ι, (ν i j - μ j) * μ j) =
          ∑ j : ι, νbar j * μ j - normμ2 := by
        calc ∑ i : κ, lam i * (∑ j : ι, (ν i j - μ j) * μ j)
            = ∑ i : κ, ∑ j : ι, (lam i * ν i j * μ j - lam i * (μ j) ^ 2) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ j : ι, ∑ i : κ, (lam i * ν i j * μ j - lam i * (μ j) ^ 2) := Finset.sum_comm
          _ = ∑ j : ι, (νbar j * μ j - (μ j) ^ 2) := Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hlam_sum, one_mul]
          _ = ∑ j : ι, νbar j * μ j - normμ2 := Finset.sum_sub_distrib _ _
      calc ∑ i : κ, 2 * lam i * (∑ j : ι, (ν i j - μ j) * μ j)
          = 2 * ∑ i : κ, lam i * (∑ j : ι, (ν i j - μ j) * μ j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 2 * (∑ j : ι, νbar j * μ j - normμ2) := by rw [hswap]
    have hcs : ∑ j : ι, νbar j * μ j ≤ Real.sqrt normνbar2 * Real.sqrt normμ2 := by
      have hsq : (∑ j : ι, νbar j * μ j) ^ 2 ≤ normνbar2 * normμ2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ νbar μ
      have hnn1 : 0 ≤ normνbar2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsqrt_le := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul hnn1] at hsqrt_le
      exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hsqrt_le)
    have hquad : ∑ i : κ, x * ((lam i) ^ 2 * normμ2 + (lam i) ^ 2 * ∑ j : ι, (ν i j) ^ 2) =
        x * ((∑ k : κ, (lam k) ^ 2) * normμ2 + ∑ k : κ, (lam k) ^ 2 * ∑ j : ι, (ν k j) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_add_distrib, hlin, hquad] at hsum1
    dsimp only [rhs]
    linarith
  by_contra hcontra
  push Not at hcontra
  have hgt_of_pos : ∀ i : κ, 0 < lam i →
      lam i * rhs < (∑ j : ι, (μ' i j) ^ 2 - normμ2) / xs i := by
    intro i hi
    have hgt : normμ2 + lam i * xs i * rhs < ∑ j : ι, (μ' i j) ^ 2 := by
      simpa only [not_le] using hcontra i hi
    rw [lt_div_iff₀ (hxs_pos i)]
    linarith
  have hstrict : ∑ i : κ, lam i * rhs < ∑ i : κ, (∑ j : ι, (μ' i j) ^ 2 - normμ2) / xs i := by
    have hle_all : ∀ i ∈ (Finset.univ : Finset κ),
        lam i * rhs ≤ (∑ j : ι, (μ' i j) ^ 2 - normμ2) / xs i := by
      intro i _
      by_cases hi : 0 < lam i
      · exact le_of_lt (hgt_of_pos i hi)
      · have hi0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam i)
        have hμeq : ∀ j, μ' i j = μ j := fun j ↦ by simp [μ', hi0]
        simp [hi0, hμeq, normμ2]
    have hex_lam : ∃ i : κ, 0 < lam i := by
      by_contra hall0
      push Not at hall0
      have hzero : ∑ i : κ, lam i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall0 i) (hlam i)
      linarith
    rcases hex_lam with ⟨i, hi⟩
    exact Finset.sum_lt_sum hle_all ⟨i, Finset.mem_univ i, hgt_of_pos i hi⟩
  rw [← Finset.sum_mul, hlam_sum, one_mul] at hstrict
  linarith

/-- Convex geometry lemma (Lemma 4.12 / eq. (11)), exact
paper formulation with `2 * (‖ν‖ / ‖μ‖) * ‖μ‖²`. (Holds unconditionally even when `‖μ‖ = 0` since
`0 / 0 * 0 = 0` in `ℝ`.) -/
theorem lemma_geometry {κ ι : Type*} [Fintype κ] [Fintype ι]
    (ν : κ → ι → ℝ) (hν : ∀ i j, 0 ≤ ν i j)
    (lam : κ → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : κ, lam i = 1)
    (μ : ι → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    {x : ℝ} (xs : κ → ℝ) (hxs_pos : ∀ i, 0 < xs i) (hxs_le : ∀ i, xs i ≤ x) :
    ∃ i : κ, 0 < lam i ∧
      let νbar : ι → ℝ := fun j ↦ ∑ k : κ, lam k * ν k j
      let μi : ι → ℝ := fun j ↦ (1 - xs i * lam i) * μ j + (xs i * lam i) * ν i j
      ∑ j : ι, (μi j) ^ 2 ≤ ∑ j : ι, (μ j) ^ 2 + lam i * xs i *
        ((2 * (Real.sqrt (∑ j : ι, (νbar j) ^ 2) / Real.sqrt (∑ j : ι, (μ j) ^ 2)) - 2 +
            x * ∑ k : κ, (lam k) ^ 2) * (∑ j : ι, (μ j) ^ 2) +
          x * ∑ k : κ, (lam k) ^ 2 * ∑ j : ι, (ν k j) ^ 2) := by
  rcases lemma_geometry_mul ν hν lam hlam hlam_sum μ hμ xs hxs_pos hxs_le with ⟨i, hi, hineq⟩
  refine ⟨i, hi, ?_⟩
  have hnorm_nn : 0 ≤ ∑ j : ι, (μ j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrew : (Real.sqrt (∑ j : ι, (∑ k : κ, lam k * ν k j) ^ 2) /
      Real.sqrt (∑ j : ι, (μ j) ^ 2)) * (∑ j : ι, (μ j) ^ 2) =
      Real.sqrt (∑ j : ι, (∑ k : κ, lam k * ν k j) ^ 2) * Real.sqrt (∑ j : ι, (μ j) ^ 2) := by
    by_cases h0 : ∑ j : ι, (μ j) ^ 2 = 0
    · simp [h0]
    · have hsqrt_ne : Real.sqrt (∑ j : ι, (μ j) ^ 2) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne hnorm_nn (Ne.symm h0)))
      calc (Real.sqrt (∑ j : ι, (∑ k : κ, lam k * ν k j) ^ 2) /
              Real.sqrt (∑ j : ι, (μ j) ^ 2)) * (∑ j : ι, (μ j) ^ 2)
          = (Real.sqrt (∑ j : ι, (∑ k : κ, lam k * ν k j) ^ 2) /
              Real.sqrt (∑ j : ι, (μ j) ^ 2)) *
              (Real.sqrt (∑ j : ι, (μ j) ^ 2) * Real.sqrt (∑ j : ι, (μ j) ^ 2)) := by
            rw [Real.mul_self_sqrt hnorm_nn]
        _ = Real.sqrt (∑ j : ι, (∑ k : κ, lam k * ν k j) ^ 2) *
              Real.sqrt (∑ j : ι, (μ j) ^ 2) := by field_simp [hsqrt_ne]
  dsimp only at hineq ⊢
  have heq_inner :
      (2 * (Real.sqrt (∑ j : ι, (∑ k : κ, lam k * ν k j) ^ 2) / Real.sqrt (∑ j : ι, (μ j) ^ 2)) -
          2 + x * ∑ k : κ, (lam k) ^ 2) * (∑ j : ι, (μ j) ^ 2) +
        x * ∑ k : κ, (lam k) ^ 2 * ∑ j : ι, (ν k j) ^ 2 =
      2 * (Real.sqrt (∑ j : ι, (∑ k : κ, lam k * ν k j) ^ 2) * Real.sqrt (∑ j : ι, (μ j) ^ 2) -
          ∑ j : ι, (μ j) ^ 2) +
        x * ((∑ k : κ, (lam k) ^ 2) * (∑ j : ι, (μ j) ^ 2) +
          ∑ k : κ, (lam k) ^ 2 * ∑ j : ι, (ν k j) ^ 2) := by linarith [hrew]
  rw [heq_inner]
  exact hineq

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Convex-combination identity for the `t`-degree measure of `Gstar + A.link v`. -/
private lemma degMeasure_add_link {A : UniformMultiHypergraph (r + 1) V}
    {Gstar : UniformMultiHypergraph r V} (hGstar : Gstar.IsNonempty)
    (v : V) {t : ℕ} (ht : t ≤ r) (T : Finset V) :
    (Gstar + A.link v).degMeasure t T =
      (1 - (A.vdeg v : ℝ) / ((Gstar + A.link v).numEdges : ℝ)) * Gstar.degMeasure t T +
      ((A.vdeg v : ℝ) / ((Gstar + A.link v).numEdges : ℝ)) * (A.link v).degMeasure t T := by
  by_cases hT : T.card = t
  · have heG : (0 : ℝ) < (Gstar.numEdges : ℝ) := Gstar.numEdges_cast_pos hGstar
    have heGv : ((Gstar + A.link v).numEdges : ℝ) = (Gstar.numEdges : ℝ) + (A.vdeg v : ℝ) := by
      rw [UniformMultiHypergraph.numEdges_add, UniformMultiHypergraph.numEdges_link, Nat.cast_add]
    have hch : (0 : ℝ) < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
    rw [(Gstar + A.link v).degMeasure_of_card_eq hT, Gstar.degMeasure_of_card_eq hT,
      (A.link v).degMeasure_of_card_eq hT, UniformMultiHypergraph.deg_add, Nat.cast_add,
      UniformMultiHypergraph.numEdges_link]
    by_cases hv0 : A.vdeg v = 0
    · have hlink0 : (A.link v).deg T = 0 := by
        have := (A.link v).deg_le_numEdges T
        rw [UniformMultiHypergraph.numEdges_link, hv0] at this
        omega
      simp [hv0, hlink0]
    · have hv_pos : (0 : ℝ) < (A.vdeg v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0)
      rw [heGv]
      have hsum_pos : (Gstar.numEdges : ℝ) + (A.vdeg v : ℝ) ≠ 0 := by positivity
      field_simp [ne_of_gt heG, ne_of_gt hv_pos, ne_of_gt hch, hsum_pos]
      ring
  · simp [UniformMultiHypergraph.degMeasure_of_card_ne _ hT]

/-- Helper sum of squares over `(t : Fin k) × {T : Finset V // T.card = t.1 + 1}` equals
`weightedDegMeasureNormSq`. -/
private lemma sum_sq_sigmaVec {k : ℕ} (H : UniformMultiHypergraph r V) {α : Fin k → ℝ}
    (hα : ∀ t, 0 ≤ α t) :
    ∑ p : (t : Fin k) × {T : Finset V // T.card = t.1 + 1},
        (Real.sqrt (α p.1) * H.degMeasure (p.1.1 + 1) p.2.1) ^ 2 =
      H.weightedDegMeasureNormSq α := by
  rw [Fintype.sum_sigma, UniformMultiHypergraph.weightedDegMeasureNormSq_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [mul_pow, Real.sq_sqrt (hα t)]
  rw [← Finset.mul_sum, UniformMultiHypergraph.degMeasureNormSq_def]
  congr 1
  refine Finset.sum_nbij (fun x ↦ x.1) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    exact ⟨⟨T, hT.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro _ _
    rfl

/-- Division-free form of the hypergraph geometric proposition (Proposition 4.11):
for nonempty `(r + 1)`-uniform `A`, nonempty `r`-uniform `Gstar`, and nonnegative `α : Fin r → ℝ`,
there exists `v : V` with `0 < A.vdeg v` such that `Gstar_v = Gstar + A.link v` satisfies the
weighted degree-measure norm-change inequality. -/
theorem prop_geometry_hypergraph_mul
    {A : UniformMultiHypergraph (r + 1) V} (hA : A.IsNonempty)
    {Gstar : UniformMultiHypergraph r V} (hGstar : Gstar.IsNonempty)
    {α : Fin r → ℝ} (hα : ∀ t, 0 ≤ α t) :
    ∃ v : V, 0 < A.vdeg v ∧
      let Gv := Gstar + A.link v
      Gv.weightedDegMeasureNormSq α ≤ Gstar.weightedDegMeasureNormSq α +
        ((A.vdeg v : ℝ) / (Gv.numEdges : ℝ)) *
          (2 * (A.weightedDegMeasureNorm α * Gstar.weightedDegMeasureNorm α -
              Gstar.weightedDegMeasureNormSq α) +
            (A.hatDelta 1 / (Gstar.numEdges : ℝ)) * Gstar.weightedDegMeasureNormSq α +
            A.hatDeltaWeighted α / (Gstar.numEdges : ℝ)) := by
  let ι := (t : Fin r) × {T : Finset V // T.card = t.1 + 1}
  let ν : V → ι → ℝ := fun v p ↦ Real.sqrt (α p.1) * (A.link v).degMeasure (p.1.1 + 1) p.2.1
  let lam : V → ℝ := fun v ↦ A.degMeasure1 v
  let μ : ι → ℝ := fun p ↦ Real.sqrt (α p.1) * Gstar.degMeasure (p.1.1 + 1) p.2.1
  let x : ℝ := ((r + 1 : ℕ) : ℝ) * (A.numEdges : ℝ) / (Gstar.numEdges : ℝ)
  let xs : V → ℝ :=
    fun v ↦ ((r + 1 : ℕ) : ℝ) * (A.numEdges : ℝ) / ((Gstar + A.link v).numEdges : ℝ)
  have hν_nn : ∀ v p, 0 ≤ ν v p := fun v p ↦
    mul_nonneg (Real.sqrt_nonneg _) ((A.link v).degMeasure_nonneg _ _)
  have hlam_nn : ∀ v, 0 ≤ lam v := fun v ↦ A.degMeasure1_nonneg v
  have hlam_sum : ∑ v : V, lam v = 1 := A.sum_degMeasure1 hA (Nat.succ_le_succ (Nat.zero_le r))
  have hμ_nn : ∀ p, 0 ≤ μ p := fun p ↦
    mul_nonneg (Real.sqrt_nonneg _) (Gstar.degMeasure_nonneg _ _)
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  have heA_pos : (0 : ℝ) < (A.numEdges : ℝ) := A.numEdges_cast_pos hA
  have heG_pos : (0 : ℝ) < (Gstar.numEdges : ℝ) := Gstar.numEdges_cast_pos hGstar
  have hxs_pos : ∀ v, 0 < xs v := fun v ↦
    div_pos (mul_pos hr1_pos heA_pos)
      (Nat.cast_pos.mpr (UniformMultiHypergraph.isNonempty_add_left hGstar))
  have hxs_le : ∀ v, xs v ≤ x := fun v ↦
    div_le_div_of_nonneg_left (le_of_lt (mul_pos hr1_pos heA_pos)) heG_pos
      (Nat.cast_le.mpr (UniformMultiHypergraph.numEdges_mono
        (UniformMultiHypergraph.le_add_right _ _)))
  rcases lemma_geometry_mul ν hν_nn lam hlam_nn hlam_sum μ hμ_nn xs hxs_pos hxs_le with
    ⟨v, hv_lam, hineq⟩
  have hv_deg : 0 < A.vdeg v := by
    by_contra h0
    have hv0 : A.vdeg v = 0 := Nat.eq_zero_of_not_pos h0
    have : lam v = 0 := by simp [lam, A.degMeasure1_eq v, hv0]
    linarith
  refine ⟨v, hv_deg, ?_⟩
  have hcoef : lam v * xs v = (A.vdeg v : ℝ) / ((Gstar + A.link v).numEdges : ℝ) := by
    dsimp only [lam, xs]
    rw [A.degMeasure1_eq v]
    have heGv_ne : ((Gstar + A.link v).numEdges : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (UniformMultiHypergraph.isNonempty_add_left hGstar))
    field_simp [ne_of_gt hr1_pos, ne_of_gt heA_pos, heGv_ne]
  have hμv_eq : ∀ p : ι,
      (1 - xs v * lam v) * μ p + xs v * lam v * ν v p =
        Real.sqrt (α p.1) * (Gstar + A.link v).degMeasure (p.1.1 + 1) p.2.1 := by
    intro p
    rw [mul_comm (xs v) (lam v), hcoef,
      degMeasure_add_link hGstar v (Nat.succ_le_of_lt p.1.2) p.2.1]
    dsimp only [μ, ν]
    ring
  have hνbar_eq : ∀ p : ι,
      ∑ u : V, lam u * ν u p = Real.sqrt (α p.1) * A.degMeasure (p.1.1 + 1) p.2.1 := fun p ↦
    fact_codegree_measure_neighbourhood_measure_alpha le_rfl hA α p.1 p.2.1
  have hnorm_Gv : ∑ p : ι, ((1 - xs v * lam v) * μ p + xs v * lam v * ν v p) ^ 2 =
      (Gstar + A.link v).weightedDegMeasureNormSq α := by
    simp_rw [hμv_eq]
    exact sum_sq_sigmaVec (Gstar + A.link v) hα
  have hnorm_G : ∑ p : ι, (μ p) ^ 2 = Gstar.weightedDegMeasureNormSq α :=
    sum_sq_sigmaVec Gstar hα
  have hnorm_A : ∑ p : ι, (∑ u : V, lam u * ν u p) ^ 2 = A.weightedDegMeasureNormSq α := by
    simp_rw [hνbar_eq]
    exact sum_sq_sigmaVec A hα
  have hlam_sq : x * ∑ u : V, (lam u) ^ 2 = A.hatDelta 1 / (Gstar.numEdges : ℝ) := by
    have h1 : ∑ u : V, (lam u) ^ 2 = A.degMeasureNormSq 1 :=
      (A.degMeasureNormSq_one_eq_sum_univ).symm
    rw [h1, UniformMultiHypergraph.hatDelta_def]
    dsimp only [x]
    simp only [Nat.cast_one, div_one]
    ring
  have hlink_sum : x * ∑ u : V, (lam u) ^ 2 * ∑ p : ι, (ν u p) ^ 2 =
      A.hatDeltaWeighted α / (Gstar.numEdges : ℝ) := by
    have hinner : ∀ u : V, ∑ p : ι, (ν u p) ^ 2 = (A.link u).weightedDegMeasureNormSq α := fun u ↦
      sum_sq_sigmaVec (A.link u) hα
    simp_rw [hinner, UniformMultiHypergraph.weightedDegMeasureNormSq_def]
    calc x * ∑ u : V, (lam u) ^ 2 * ∑ t : Fin r, α t * (A.link u).degMeasureNormSq (t.1 + 1)
        = ∑ u : V, ∑ t : Fin r,
            x * (α t * ((A.degMeasure1 u) ^ 2 * (A.link u).degMeasureNormSq (t.1 + 1))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [lam]; ring
      _ = ∑ t : Fin r,
            x * (α t * ∑ u : V, (A.degMeasure1 u) ^ 2 * (A.link u).degMeasureNormSq (t.1 + 1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = A.hatDeltaWeighted α / (Gstar.numEdges : ℝ) := by
          rw [UniformMultiHypergraph.hatDeltaWeighted_def, Finset.sum_div]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [fact_codegree_measure_norm_square hA (Nat.succ_le_of_lt t.2),
            UniformMultiHypergraph.hatDelta_def]
          have hnat : (t.1 + 1 + 1 : ℕ) = t.1 + 2 := by omega
          rw [hnat]
          dsimp only [x]
          ring
  dsimp only at hineq ⊢
  rw [hnorm_Gv, hnorm_G, hnorm_A, hcoef] at hineq
  have hmul_dist : x * ((∑ k : V, (lam k) ^ 2) * Gstar.weightedDegMeasureNormSq α +
      ∑ k : V, (lam k) ^ 2 * ∑ j : ι, (ν k j) ^ 2) =
      (x * ∑ k : V, (lam k) ^ 2) * Gstar.weightedDegMeasureNormSq α +
      x * ∑ k : V, (lam k) ^ 2 * ∑ j : ι, (ν k j) ^ 2 := by ring
  rw [hmul_dist, hlam_sq, hlink_sum] at hineq
  rw [UniformMultiHypergraph.weightedDegMeasureNorm_def,
    UniformMultiHypergraph.weightedDegMeasureNorm_def]
  linarith

/-- Hypergraph geometric proposition (Proposition 4.11 /
eq. (9)), exact paper formulation. -/
theorem prop_geometry_hypergraph
    {A : UniformMultiHypergraph (r + 1) V} (hA : A.IsNonempty)
    {Gstar : UniformMultiHypergraph r V} (hGstar : Gstar.IsNonempty)
    {α : Fin r → ℝ} (hα : ∀ t, 0 ≤ α t) :
    ∃ v : V, 0 < A.vdeg v ∧
      let Gv := Gstar + A.link v
      Gv.weightedDegMeasureNormSq α ≤ Gstar.weightedDegMeasureNormSq α +
        ((A.vdeg v : ℝ) / (Gv.numEdges : ℝ)) *
          ((2 * (A.weightedDegMeasureNorm α / Gstar.weightedDegMeasureNorm α) - 2 +
              A.hatDelta 1 / (Gstar.numEdges : ℝ)) * Gstar.weightedDegMeasureNormSq α +
            A.hatDeltaWeighted α / (Gstar.numEdges : ℝ)) := by
  rcases prop_geometry_hypergraph_mul hA hGstar hα with ⟨v, hv, hineq⟩
  refine ⟨v, hv, ?_⟩
  have hnn : 0 ≤ Gstar.weightedDegMeasureNormSq α := Gstar.weightedDegMeasureNormSq_nonneg hα
  have hrew : (A.weightedDegMeasureNorm α / Gstar.weightedDegMeasureNorm α) *
      Gstar.weightedDegMeasureNormSq α =
      A.weightedDegMeasureNorm α * Gstar.weightedDegMeasureNorm α := by
    by_cases h0 : Gstar.weightedDegMeasureNormSq α = 0
    · simp [UniformMultiHypergraph.weightedDegMeasureNorm_def, h0]
    · have hne : Gstar.weightedDegMeasureNorm α ≠ 0 := by
        rw [UniformMultiHypergraph.weightedDegMeasureNorm_def]
        exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm h0)))
      have hsq : Gstar.weightedDegMeasureNorm α * Gstar.weightedDegMeasureNorm α =
          Gstar.weightedDegMeasureNormSq α := by
        rw [← sq, Gstar.weightedDegMeasureNorm_sq hα]
      calc (A.weightedDegMeasureNorm α / Gstar.weightedDegMeasureNorm α) *
              Gstar.weightedDegMeasureNormSq α
          = (A.weightedDegMeasureNorm α / Gstar.weightedDegMeasureNorm α) *
              (Gstar.weightedDegMeasureNorm α * Gstar.weightedDegMeasureNorm α) := by rw [hsq]
        _ = A.weightedDegMeasureNorm α * Gstar.weightedDegMeasureNorm α := by field_simp [hne]
  dsimp only at hineq ⊢
  have heq : (2 * (A.weightedDegMeasureNorm α / Gstar.weightedDegMeasureNorm α) - 2 +
        A.hatDelta 1 / (Gstar.numEdges : ℝ)) * Gstar.weightedDegMeasureNormSq α +
      A.hatDeltaWeighted α / (Gstar.numEdges : ℝ) =
      2 * (A.weightedDegMeasureNorm α * Gstar.weightedDegMeasureNorm α -
        Gstar.weightedDegMeasureNormSq α) +
      (A.hatDelta 1 / (Gstar.numEdges : ℝ)) * Gstar.weightedDegMeasureNormSq α +
      A.hatDeltaWeighted α / (Gstar.numEdges : ℝ) := by linarith [hrew]
  rw [heq]
  exact hineq

end Geometry

end Papers.arxiv_1910_09208

end
