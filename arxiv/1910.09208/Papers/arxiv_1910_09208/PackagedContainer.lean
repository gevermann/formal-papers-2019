module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1910_09208.MainContainer

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Maximum-Degree Supersaturation and the Packaged Container Theorem

This module formalizes the maximum-`1`-degree supersaturation lemma and the iterative packaged
container theorem (together with their specializations to canonical simple uniform hypergraphs
`TauCeti.UniformHypergraph`) from Sections 1.4 and 2.4 of Balogh and Samotij,
*An efficient container lemma* (`arXiv:1910.09208v2`):

1. **Maximum-`1`-degree regularisation (Lemma 2.2)**: any `s`-uniform
   hypergraph `H` in which every vertex set `W` of size `|W| ≥ (1 - β)|V|` induces at least `M`
   edges contains a subhypergraph `H' ≤ H` with `e(H') ≥ M` and
   `Δ₁(H') ≤ ⌈(s / β) · e(H') / |V|⌉`.
2. **Packaged container theorem (Theorem 1.6)**: iterative container tree
   refinement applying `lemma_Delta_1_supersaturation` and `thm_main_simple` to induced
   subhypergraphs `H[C]` for up to `⌊10⁴ s⁵ β⁻¹ log(1 / α)⌋ + 1` levels, producing at most
   `exp(10⁴ s⁵ β⁻¹ log(e / α) · q log(e / q) · |V|)` containers covering all independent sets of
   `H`, each either of size `≤ α |V|` or containing a large sparse subset `W ⊆ C` with
   `|W| ≥ (1 - β)|C|` and `e(H[W]) < E`.
3. **Canonical `TauCeti.UniformHypergraph` specializations**:
   `lemma_Delta_1_supersaturation_uniformHypergraph` and `thm_main_packaged_uniformHypergraph`.

## Main declarations

- `Papers.arxiv_1910_09208.lemma_Delta_1_supersaturation`: maximum-`1`-degree subhypergraph
  extraction (Lemma 2.2).
- `Papers.arxiv_1910_09208.thm_main_packaged`: packaged iterative container theorem
  (Theorem 1.6).
- `Papers.arxiv_1910_09208.lemma_Delta_1_supersaturation_uniformHypergraph`,
  `Papers.arxiv_1910_09208.thm_main_packaged_uniformHypergraph`: canonical simple-hypergraph
  versions on `TauCeti.UniformHypergraph`.

## Source correspondence

- Lemma 2.2 → `lemma_Delta_1_supersaturation`,
  `lemma_Delta_1_supersaturation_uniformHypergraph`
- Theorem 1.6 → `thm_main_packaged`, `thm_main_packaged_uniformHypergraph`

-/

public section

namespace Papers.arxiv_1910_09208

open Finset

/-! ### 1. Maximum-`1`-Degree Supersaturation (Lemma 2.2) -/

/-- Maximum-`1`-degree regularisation of robustly dense uniform hypergraphs
(Lemma 2.2): if every subset `W ⊆ V` with `|W| ≥ (1 - β)|V|`
induces at least `M` edges in `H`, then `H` contains a subhypergraph `H' ≤ H` with `e(H') ≥ M`
and `Δ₁(H') ≤ ⌈(s / β) · e(H') / |V|⌉`. -/
theorem lemma_Delta_1_supersaturation {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformMultiHypergraph s V) {β M : ℝ} (hβ : 0 < β) (hM : 0 < M)
    (hdense : ∀ W : Finset V,
      (1 - β) * (Fintype.card V : ℝ) ≤ (W.card : ℝ) → M ≤ ((H.induce W).numEdges : ℝ)) :
    ∃ H' : UniformMultiHypergraph s V,
      H' ≤ H ∧
      M ≤ (H'.numEdges : ℝ) ∧
      H'.maxDeg 1 ≤ Nat.ceil ((s : ℝ) / β * (H'.numEdges : ℝ) / (Fintype.card V : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · -- Edge case `s = 0`: every `1`-degree in `H` is `0`, and `W = univ` gives `M ≤ e(H)`.
    refine ⟨H, le_rfl, ?_, ?_⟩
    · have huniv_card : (1 - β) * (Fintype.card V : ℝ) ≤ ((Finset.univ : Finset V).card : ℝ) := by
        rw [Finset.card_univ]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
      have hind_eq : H.induce Finset.univ = H := by
        ext e; simp [Finset.subset_univ e]
      simpa [hind_eq] using hdense Finset.univ huniv_card
    · rw [H.maxDeg_one_le_iff]
      intro v
      have hv0 : H.vdeg v = 0 := by
        rw [H.vdeg_def]
        exact H.deg_eq_zero_of_card_gt (by simp)
      rw [hv0]
      exact Nat.zero_le _
  · -- Main case `1 ≤ s`.
    have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have hne : (Finset.univ : Finset V).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        have hV0 : Fintype.card V = 0 := by
          rw [← Finset.card_univ, h0, Finset.card_empty]
        have hempty_card : (1 - β) * (Fintype.card V : ℝ) ≤ ((∅ : Finset V).card : ℝ) := by
          simp [hV0]
        have hM0 := hdense ∅ hempty_card
        have hind0 : (H.induce ∅).numEdges = 0 := by
          rw [UniformMultiHypergraph.numEdges_eq_sum_univ]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          rw [UniformMultiHypergraph.induce_mult]
          split_ifs with he0
          · rw [Finset.subset_empty] at he0
            subst he0
            exact H.mult_eq_zero_of_card_ne (by rw [Finset.card_empty]; exact hs_pos.ne)
          · rfl
        rw [hind0, Nat.cast_zero] at hM0
        linarith
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    set D : ℕ := Nat.ceil ((s : ℝ) / β * M / (Fintype.card V : ℝ))
    have hD_pos : 0 < D := Nat.ceil_pos.mpr (by positivity)
    let K_set : Finset ℕ := (Finset.range (H.numEdges + 1)).filter
      (fun k ↦ ∃ H' : UniformMultiHypergraph s V,
        H' ≤ H ∧ H'.maxDeg 1 ≤ D ∧ H'.numEdges = k)
    have h0_mem : 0 ∈ K_set := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.succ_pos _, 0, UniformMultiHypergraph.zero_le H, ?_,
        UniformMultiHypergraph.numEdges_zero⟩
      rw [UniformMultiHypergraph.maxDeg_one_le_iff]
      intro v
      simp
    have hK_ne : K_set.Nonempty := ⟨0, h0_mem⟩
    let k_max : ℕ := K_set.max' hK_ne
    have hk_mem : k_max ∈ K_set := Finset.max'_mem K_set hK_ne
    rcases (Finset.mem_filter.mp hk_mem).2 with ⟨H', hH'_le, hH'_deg, hH'_edges⟩
    let X : Finset V := Finset.univ.filter (fun v ↦ H'.vdeg v = D)
    have hind_le : H.induce (Finset.univ \ X) ≤ H' := by
      intro e
      rw [UniformMultiHypergraph.induce_mult]
      split_ifs with heX
      · by_contra hlt
        have he_lt : H'.mult e < H.mult e := Nat.lt_of_not_ge hlt
        have he_card : e.card = s := H.card_eq_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) he_lt)
        let E₁ : UniformMultiHypergraph s V :=
          UniformMultiHypergraph.ofSimpleEdges {e} (fun e' he' ↦ by
            rw [Finset.mem_singleton] at he'; subst he'; exact he_card)
        let H'' : UniformMultiHypergraph s V := H' + E₁
        have hH''_le : H'' ≤ H := by
          intro e'
          simp only [H'', E₁, UniformMultiHypergraph.add_mult,
            UniformMultiHypergraph.ofSimpleEdges_mult, Finset.mem_singleton]
          split_ifs with heq
          · subst heq; omega
          · exact hH'_le e'
        have hH''_edges : H''.numEdges = k_max + 1 := by
          simp [H'', E₁, hH'_edges]
        have hH''_deg : H''.maxDeg 1 ≤ D := by
          rw [H''.maxDeg_one_le_iff]
          intro v
          rw [UniformMultiHypergraph.vdeg_add]
          by_cases hvX : v ∈ X
          · have hv_not_e : v ∉ e := by
              intro hve
              have := heX hve
              exact (Finset.mem_sdiff.mp this).2 hvX
            have hE1_zero : E₁.vdeg v = 0 := by
              rw [E₁.vdeg_def, E₁.deg_eq_sum_univ]
              refine Finset.sum_eq_zero fun e' _ ↦ ?_
              split_ifs with hve'
              · simp only [E₁, UniformMultiHypergraph.ofSimpleEdges_mult, Finset.mem_singleton]
                rw [ite_eq_right_iff]
                rintro rfl
                exact absurd (Finset.singleton_subset_iff.mp hve') hv_not_e
              · rfl
            have hvD : H'.vdeg v = D := (Finset.mem_filter.mp hvX).2
            omega
          · have hv_le : H'.vdeg v ≤ D := (H'.vdeg_le_maxDeg_one v).trans hH'_deg
            have hv_ne : H'.vdeg v ≠ D :=
              fun h ↦ hvX (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
            have hE1_le : E₁.vdeg v ≤ 1 := by
              have h1 := E₁.vdeg_le_numEdges v
              simpa [E₁] using h1
            omega
        have hk1_mem : k_max + 1 ∈ K_set := by
          rw [Finset.mem_filter, Finset.mem_range]
          have hle_tot : k_max + 1 ≤ H.numEdges :=
            hH''_edges ▸ UniformMultiHypergraph.numEdges_mono hH''_le
          exact ⟨Nat.lt_succ_of_le hle_tot, H'', hH''_le, hH''_deg, hH''_edges⟩
        have hcontra := Finset.le_max' K_set (k_max + 1) hk1_mem
        omega
      · exact Nat.zero_le _
    have hM_le : M ≤ (H'.numEdges : ℝ) := by
      by_cases hX_small : (X.card : ℝ) ≤ β * (Fintype.card V : ℝ)
      · let W : Finset V := Finset.univ \ X
        have hW_card : (1 - β) * (Fintype.card V : ℝ) ≤ (W.card : ℝ) := by
          have hc : W.card = Fintype.card V - X.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
          have hcR : (W.card : ℝ) = (Fintype.card V : ℝ) - (X.card : ℝ) := by
            rw [hc, Nat.cast_sub (Finset.card_le_univ X)]
          linarith
        have hMW := hdense W hW_card
        have hnum_le : ((H.induce W).numEdges : ℝ) ≤ (H'.numEdges : ℝ) := by
          exact_mod_cast UniformMultiHypergraph.numEdges_mono hind_le
        exact hMW.trans hnum_le
      · have hX_large : β * (Fintype.card V : ℝ) < (X.card : ℝ) := not_le.mp hX_small
        have hsum_ge : X.card * D ≤ s * H'.numEdges := by
          have h1 : ∑ _v ∈ X, D ≤ ∑ v : V, H'.vdeg v := by
            calc ∑ _v ∈ X, D
                = ∑ v ∈ X, H'.vdeg v :=
                  Finset.sum_congr rfl fun v hv ↦ ((Finset.mem_filter.mp hv).2).symm
              _ ≤ ∑ v ∈ (Finset.univ : Finset V), H'.vdeg v :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ X)
          simpa [Finset.sum_const, smul_eq_mul, H'.sum_vdeg] using h1
        have hsumR : (X.card : ℝ) * (D : ℝ) ≤ (s : ℝ) * (H'.numEdges : ℝ) := by
          exact_mod_cast hsum_ge
        have hD_ge : (s : ℝ) / β * M / (Fintype.card V : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
        have hfrac_pos : 0 < (s : ℝ) / β * M / (Fintype.card V : ℝ) := by positivity
        have hprod : (s : ℝ) * M < (s : ℝ) * (H'.numEdges : ℝ) := by
          calc (s : ℝ) * M
              = (β * (Fintype.card V : ℝ)) * ((s : ℝ) / β * M / (Fintype.card V : ℝ)) := by
                field_simp [ne_of_gt hβ, ne_of_gt hV_pos]
            _ < (X.card : ℝ) * ((s : ℝ) / β * M / (Fintype.card V : ℝ)) :=
                mul_lt_mul_of_pos_right hX_large hfrac_pos
            _ ≤ (X.card : ℝ) * (D : ℝ) :=
                mul_le_mul_of_nonneg_left hD_ge (Nat.cast_nonneg _)
            _ ≤ (s : ℝ) * (H'.numEdges : ℝ) := hsumR
        exact le_of_lt (lt_of_mul_lt_mul_left hprod hsR.le)
    refine ⟨H', hH'_le, hM_le, hH'_deg.trans (Nat.ceil_mono ?_)⟩
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left hM_le (by positivity)

/-! ### 2. Iterative Packaged Container Theorem (Theorem 1.6) -/

section PackagedHelpers

private def subtypeEmb {V : Type*} (C : Finset V) : ↥C ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma map_subtypeEmb_subset {V : Type*} {C : Finset V} (S : Finset ↥C) :
    S.map (subtypeEmb C) ⊆ C := by
  intro v hv
  rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
  exact u.2

private lemma exists_map_subtypeEmb_of_subset {V : Type*} {C e : Finset V}
    (heC : e ⊆ C) : ∃ e' : Finset ↥C, e'.map (subtypeEmb C) = e := by
  classical
  refine ⟨C.attach.filter (fun u ↦ u.1 ∈ e), ?_⟩
  ext v
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and, subtypeEmb,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨u, hu, hvu⟩ ↦ hvu ▸ hu, fun hve ↦ ⟨⟨v, heC hve⟩, hve, rfl⟩⟩

/-- Restriction of an `s`-uniform multi-hypergraph `H` on `V` to the vertex subtype `↥C` of a
subset `C : Finset V`. -/
private def restrictToSubtype {s : ℕ} {V : Type*} (H : UniformMultiHypergraph s V)
    (C : Finset V) : UniformMultiHypergraph s ↥C where
  mult e' := H.mult (e'.map (subtypeEmb C))
  card_eq_of_pos _ he' := by
    simpa [Finset.card_map] using H.card_eq_of_pos he'

@[simp]
private lemma restrictToSubtype_mult {s : ℕ} {V : Type*} (H : UniformMultiHypergraph s V)
    (C : Finset V) (e' : Finset ↥C) :
    (restrictToSubtype H C).mult e' = H.mult (e'.map (subtypeEmb C)) := rfl

private lemma restrictToSubtype_induce_numEdges {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformMultiHypergraph s V) (C : Finset V) (W' : Finset ↥C) :
    ((restrictToSubtype H C).induce W').numEdges =
      (H.induce (W'.map (subtypeEmb C))).numEdges := by
  let embSet : Finset ↥C ↪ Finset V :=
    ⟨fun e' ↦ e'.map (subtypeEmb C), fun _ _ h ↦ Finset.map_inj.mp h⟩
  rw [UniformMultiHypergraph.numEdges_eq_sum_univ, UniformMultiHypergraph.numEdges_eq_sum_univ]
  have h1 : ∑ e' : Finset ↥C, ((restrictToSubtype H C).induce W').mult e' =
      ∑ e ∈ (Finset.univ : Finset (Finset ↥C)).map embSet,
        (H.induce (W'.map (subtypeEmb C))).mult e := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    have hemb : embSet e' = e'.map (subtypeEmb C) := rfl
    simp only [hemb, UniformMultiHypergraph.induce_mult, restrictToSubtype_mult,
      Finset.map_subset_map]
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he_not ↦ ?_
  rw [UniformMultiHypergraph.induce_mult, ite_eq_right_iff]
  intro heW
  exfalso
  rcases exists_map_subtypeEmb_of_subset (heW.trans (map_subtypeEmb_subset W')) with ⟨e', rfl⟩
  exact he_not (Finset.mem_map.mpr ⟨e', Finset.mem_univ e', rfl⟩)

private lemma restrictToSubtype_maxDeg_le {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformMultiHypergraph s V) (C : Finset V) (t : ℕ) :
    (restrictToSubtype H C).maxDeg t ≤ H.maxDeg t := by
  rw [UniformMultiHypergraph.maxDeg_le_iff]
  intro T' hT'
  have hdeg_le : (restrictToSubtype H C).deg T' ≤ H.deg (T'.map (subtypeEmb C)) := by
    let embSet : Finset ↥C ↪ Finset V :=
      ⟨fun e' ↦ e'.map (subtypeEmb C), fun _ _ h ↦ Finset.map_inj.mp h⟩
    rw [UniformMultiHypergraph.deg_eq_sum_univ, UniformMultiHypergraph.deg_eq_sum_univ]
    have hmap : ∑ e' : Finset ↥C,
          (if T' ⊆ e' then (restrictToSubtype H C).mult e' else 0) =
        ∑ e ∈ (Finset.univ : Finset (Finset ↥C)).map embSet,
          (if T'.map (subtypeEmb C) ⊆ e then H.mult e else 0) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      have hemb : embSet e' = e'.map (subtypeEmb C) := rfl
      simp only [hemb, restrictToSubtype_mult, Finset.map_subset_map]
    rw [hmap]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact hdeg_le.trans (H.deg_le_maxDeg (by simpa [Finset.card_map] using hT'))

/-- Binomial partial-sum estimate `∑_{i=0}^{⌊q m⌋} C(m, i) ≤ (e / q)^{q m} ≤ (e / q)^{q n}`
written in `exp` form (Section 2.4, equation for `|𝒞_C|`). -/
private lemma card_small_subsets_le_exp {U : Type*} [Fintype U]
    {𝒮 : Finset (Finset U)} {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1)
    {n : ℕ} (hm_le : Fintype.card U ≤ n)
    (hcard : ∀ T ∈ 𝒮, (T.card : ℝ) ≤ q * (Fintype.card U : ℝ)) :
    (𝒮.card : ℝ) ≤ Real.exp (q * Real.log (Real.exp 1 / q) * (n : ℝ)) := by
  classical
  set m : ℕ := Fintype.card U
  set k : ℕ := Nat.floor (q * (m : ℝ))
  have hk_le_qm : (k : ℝ) ≤ q * (m : ℝ) := Nat.floor_le (by positivity)
  have hk_le_m : k ≤ m := by
    have h1 : (k : ℝ) ≤ (m : ℝ) :=
      hk_le_qm.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hq_lt.le)
    exact_mod_cast h1
  have hsub_biUnion :
      𝒮 ⊆ (Finset.range (k + 1)).biUnion (fun i ↦ (Finset.univ : Finset U).powersetCard i) := by
    intro T hT
    rw [Finset.mem_biUnion]
    refine ⟨T.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hcard T hT))), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩
  have hcard_nat : 𝒮.card ≤ ∑ i ∈ Finset.range (k + 1), m.choose i := by
    calc 𝒮.card
        ≤ ((Finset.range (k + 1)).biUnion
            (fun i ↦ (Finset.univ : Finset U).powersetCard i)).card :=
          Finset.card_le_card hsub_biUnion
      _ ≤ ∑ i ∈ Finset.range (k + 1), ((Finset.univ : Finset U).powersetCard i).card :=
          Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range (k + 1), m.choose i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_powersetCard, Finset.card_univ]
  have hweighted_le :
      q ^ (q * (m : ℝ)) * (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ)) ≤ (q + 1) ^ m := by
    rw [Finset.mul_sum]
    have hstep1 :
        ∑ i ∈ Finset.range (k + 1), q ^ (q * (m : ℝ)) * (m.choose i : ℝ) ≤
          ∑ i ∈ Finset.range (k + 1), q ^ i * (m.choose i : ℝ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : (i : ℝ) ≤ q * (m : ℝ) := by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (Nat.cast_le.mpr hik).trans hk_le_qm
      have hpow : q ^ (q * (m : ℝ)) ≤ q ^ i := by
        rw [← Real.rpow_natCast q i]
        exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt.le hi_le
      exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
    have hstep2 :
        ∑ i ∈ Finset.range (k + 1), q ^ i * (m.choose i : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), q ^ i * 1 ^ (m - i) * (m.choose i : ℝ) := by
      have hsub_r : Finset.range (k + 1) ⊆ Finset.range (m + 1) :=
        Finset.range_mono (Nat.add_le_add_right hk_le_m 1)
      have heq_s : ∑ i ∈ Finset.range (k + 1), q ^ i * (m.choose i : ℝ) =
          ∑ i ∈ Finset.range (k + 1), q ^ i * 1 ^ (m - i) * (m.choose i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ by simp
      rw [heq_s]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ ↦ by positivity
    exact hstep1.trans (hstep2.trans_eq (add_pow q 1 m).symm)
  have h1pq_le : (q + 1) ^ m ≤ Real.exp (q * (m : ℝ)) := by
    calc (q + 1) ^ m ≤ (Real.exp q) ^ m :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp q) m
      _ = Real.exp ((m : ℝ) * q) := (Real.exp_nat_mul q m).symm
      _ = Real.exp (q * (m : ℝ)) := by ring_nf
  have hsum_le_exp :
      (∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ)) ≤
        Real.exp (q * Real.log (Real.exp 1 / q) * (m : ℝ)) := by
    have hrpow_eq : q ^ (q * (m : ℝ)) = Real.exp (Real.log q * (q * (m : ℝ))) :=
      Real.rpow_def_of_pos hq_pos _
    rw [hrpow_eq] at hweighted_le
    have hmul := mul_le_mul_of_nonneg_left (hweighted_le.trans h1pq_le)
      (Real.exp_pos (-(Real.log q * (q * (m : ℝ))))).le
    have hlhs : Real.exp (-(Real.log q * (q * (m : ℝ)))) *
        (Real.exp (Real.log q * (q * (m : ℝ))) *
          ∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ)) =
        ∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hlog_eq : Real.log (Real.exp 1 / q) = 1 - Real.log q := by
      rw [Real.log_div (Real.exp_pos 1).ne' hq_pos.ne', Real.log_exp]
    have hrhs : Real.exp (-(Real.log q * (q * (m : ℝ)))) * Real.exp (q * (m : ℝ)) =
        Real.exp (q * Real.log (Real.exp 1 / q) * (m : ℝ)) := by
      rw [← Real.exp_add, hlog_eq]
      congr 1
      ring
    rwa [hlhs, hrhs] at hmul
  have hcoef_nn : 0 ≤ q * Real.log (Real.exp 1 / q) := by
    have h1_lt_eq : 1 < Real.exp 1 / q := by
      have hexp1 : (1 : ℝ) < Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      rw [one_lt_div hq_pos]
      exact hq_lt.trans hexp1
    exact mul_nonneg hq_pos.le (Real.log_pos h1_lt_eq).le
  have hm_le_R : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm_le
  have hexp_mono :
      Real.exp (q * Real.log (Real.exp 1 / q) * (m : ℝ)) ≤
        Real.exp (q * Real.log (Real.exp 1 / q) * (n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le_R hcoef_nn)
  have hcard_R : (𝒮.card : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ) := by
    exact_mod_cast hcard_nat
  exact hcard_R.trans (hsum_le_exp.trans hexp_mono)

end PackagedHelpers

/-- Packaged iterative container theorem (Theorem 1.6): under upper bounds on
`Δ_t(H)` for `2 ≤ t ≤ s`, every independent set of `H` is contained in one of at most
`exp(10⁴ s⁵ β⁻¹ log(e / α) · q log(e / q) · |V|)` containers `C`, each either small
(`|C| ≤ α |V|`) or containing a large sparse subset `W ⊆ C` (`|W| ≥ (1 - β)|C|`, `e(H[W]) < E`).
-/
theorem thm_main_packaged {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hs : 1 ≤ s) {H : UniformMultiHypergraph s V} (hH : H.IsNonempty)
    {α β q E : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (hq_pos : 0 < q) (hq_lt : q < 1)
    (hVE : (Fintype.card V : ℝ) ≤ E)
    (hαβq : 10 ^ 9 * (s : ℝ) ^ 7 ≤ α * β * q * (Fintype.card V : ℝ))
    (hqβ : 10 ^ 4 * (s : ℝ) ^ 5 * q ≤ β)
    (hDelta : ∀ t : ℕ, 2 ≤ t → t ≤ s →
      (H.maxDeg t : ℝ) ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card V : ℝ)) :
    ∃ 𝒞 : Finset (Finset V),
      (𝒞.card : ℝ) ≤
        Real.exp (10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) *
          q * Real.log (Real.exp 1 / q) * (Fintype.card V : ℝ)) ∧
      (∀ I : Finset V, H.IsIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
      (∀ C ∈ 𝒞, (C.card : ℝ) ≤ α * (Fintype.card V : ℝ) ∨
        ∃ W ⊆ C, (1 - β) * (C.card : ℝ) ≤ (W.card : ℝ) ∧ ((H.induce W).numEdges : ℝ) < E) := by
  classical
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le Nat.zero_lt_one hs
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by linarith
  -- Derive `0 < |V|` directly from `hH : H.IsNonempty` and `hs : 1 ≤ s`.
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have hsum := H.sum_vdeg
    have hne : (Finset.univ : Finset V).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0, Finset.sum_empty] at hsum
      have : 0 < s * H.numEdges := Nat.mul_pos hs_pos hH
      omega
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hE_pos : 0 < E := lt_of_lt_of_le hV_pos hVE
  let IsGoodContainer : Finset V → Prop := fun C ↦
    (C.card : ℝ) ≤ α * (Fintype.card V : ℝ) ∨
      ∃ W ⊆ C, (1 - β) * (C.card : ℝ) ≤ (W.card : ℝ) ∧ ((H.induce W).numEdges : ℝ) < E
  set B : ℝ := Real.exp (q * Real.log (Real.exp 1 / q) * (Fintype.card V : ℝ))
  set γ : ℝ := β / (10 ^ 4 * (s : ℝ) ^ 5)
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt_one : γ < 1 := by
    dsimp only [γ]
    rw [div_lt_one (by positivity)]
    have hs5 : (1 : ℝ) ≤ (s : ℝ) ^ 5 := one_le_pow₀ hsR
    linarith
  have h1_lt_eq : 1 < Real.exp 1 / q := by
    rw [one_lt_div hq_pos]
    exact hq_lt.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hqlog_pos : 0 < q * Real.log (Real.exp 1 / q) :=
    mul_pos hq_pos (Real.log_pos h1_lt_eq)
  have h1_le_B : 1 ≤ B := Real.one_le_exp (mul_pos hqlog_pos hV_pos).le
  -- Single-step container expansion on a non-good vertex set `C`.
  have hstep_exists : ∀ C : Finset V, ¬ IsGoodContainer C →
      ∃ 𝒞_C : Finset (Finset V),
        (𝒞_C.card : ℝ) ≤ B ∧
        (∀ I : Finset V, H.IsIndep I → I ⊆ C → ∃ D ∈ 𝒞_C, I ⊆ D) ∧
        (∀ D ∈ 𝒞_C, (D.card : ℝ) ≤ (1 - γ) * (C.card : ℝ)) := by
    intro C hnot_good
    dsimp only [IsGoodContainer] at hnot_good
    rw [not_or, not_le] at hnot_good
    rcases hnot_good with ⟨hC_gt, hC_dense_neg⟩
    have hC_dense : ∀ W ⊆ C, (1 - β) * (C.card : ℝ) ≤ (W.card : ℝ) →
        E ≤ ((H.induce W).numEdges : ℝ) := by
      intro W hWC hWcard
      by_contra hlt
      exact hC_dense_neg ⟨W, hWC, hWcard, not_le.mp hlt⟩
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := lt_trans (mul_pos hα_pos hV_pos) hC_gt
    have hC_le_V : (C.card : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_univ C)
    let HC : UniformMultiHypergraph s ↥C := restrictToSubtype H C
    have hcard_coe : (Fintype.card ↥C : ℝ) = (C.card : ℝ) := by simp
    have hHC_dense : ∀ W' : Finset ↥C,
        (1 - β) * (Fintype.card ↥C : ℝ) ≤ (W'.card : ℝ) →
          E ≤ ((HC.induce W').numEdges : ℝ) := by
      intro W' hW'
      rw [restrictToSubtype_induce_numEdges]
      refine hC_dense (W'.map (subtypeEmb C)) (map_subtypeEmb_subset W') ?_
      simpa [Finset.card_map, hcard_coe] using hW'
    rcases lemma_Delta_1_supersaturation HC hβ_pos hE_pos hHC_dense with
      ⟨H', hH'_le, hE_le_H', hH'_deg1⟩
    have hH'_pos_R : 0 < (H'.numEdges : ℝ) := lt_of_lt_of_le hE_pos hE_le_H'
    have hH'_ne : H'.IsNonempty := by
      rw [UniformMultiHypergraph.isNonempty_iff]
      exact_mod_cast hH'_pos_R
    let K : ℝ := 2 * (s : ℝ) / β
    have hK_pos : 0 < K := by positivity
    have h1_le_K : 1 ≤ K := by
      dsimp only [K]
      rw [ one_le_div hβ_pos ]
      linarith
    have hqC : 10 ^ 8 * (s : ℝ) ^ 6 * K ≤ q * (Fintype.card ↥C : ℝ) := by
      rw [hcard_coe]
      have h1 : 10 ^ 8 * (s : ℝ) ^ 6 * K ≤ 10 ^ 9 * (s : ℝ) ^ 7 / β := by
        dsimp only [K]
        rw [show 10 ^ 8 * (s : ℝ) ^ 6 * (2 * (s : ℝ) / β) =
            (2 * 10 ^ 8 : ℝ) * ((s : ℝ) ^ 7 / β) by ring,
          show 10 ^ 9 * (s : ℝ) ^ 7 / β = (10 ^ 9 : ℝ) * ((s : ℝ) ^ 7 / β) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have h2 : 10 ^ 9 * (s : ℝ) ^ 7 / β ≤ q * (α * (Fintype.card V : ℝ)) := by
        rw [div_le_iff₀ hβ_pos]
        linarith
      have h3 : q * (α * (Fintype.card V : ℝ)) ≤ q * (C.card : ℝ) :=
        mul_le_mul_of_nonneg_left hC_gt.le hq_pos.le
      exact h1.trans (h2.trans h3)
    have hH'_Delta : ∀ t : ℕ, 1 ≤ t → t ≤ s →
        (H'.maxDeg t : ℝ) ≤
          K * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (H'.numEdges : ℝ) /
            (Fintype.card ↥C : ℝ) := by
      intro t ht1 hts
      rw [hcard_coe]
      by_cases ht_eq1 : t = 1
      · subst ht_eq1
        simp only [Nat.sub_self, pow_zero, mul_one]
        have hdeg1_R : (H'.maxDeg 1 : ℝ) ≤
            (Nat.ceil ((s : ℝ) / β * (H'.numEdges : ℝ) / (C.card : ℝ)) : ℝ) := by
          rw [← hcard_coe]
          exact_mod_cast hH'_deg1
        have hx_ge_1 : 1 ≤ (s : ℝ) / β * (H'.numEdges : ℝ) / (C.card : ℝ) := by
          have hs_div_β : 1 ≤ (s : ℝ) / β := (one_le_div hβ_pos).mpr (hβ_lt.le.trans hsR)
          have he_div_C : 1 ≤ (H'.numEdges : ℝ) / (C.card : ℝ) :=
            (one_le_div hC_pos).mpr (hC_le_V.trans (hVE.trans hE_le_H'))
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ ((s : ℝ) / β) * ((H'.numEdges : ℝ) / (C.card : ℝ)) :=
                mul_le_mul hs_div_β he_div_C zero_le_one (by positivity)
            _ = (s : ℝ) / β * (H'.numEdges : ℝ) / (C.card : ℝ) := by ring
        have hceil_lt := Nat.ceil_lt_add_one (by linarith :
          0 ≤ (s : ℝ) / β * (H'.numEdges : ℝ) / (C.card : ℝ))
        have h2x : (Nat.ceil ((s : ℝ) / β * (H'.numEdges : ℝ) / (C.card : ℝ)) : ℝ) ≤
            K * (H'.numEdges : ℝ) / (C.card : ℝ) := by
          dsimp only [K]
          have hrew : 2 * (s : ℝ) / β * (H'.numEdges : ℝ) / (C.card : ℝ) =
              2 * ((s : ℝ) / β * (H'.numEdges : ℝ) / (C.card : ℝ)) := by ring
          rw [hrew]
          linarith
        exact hdeg1_R.trans h2x
      · have ht2 : 2 ≤ t := by omega
        have hmono1 : (H'.maxDeg t : ℝ) ≤ (H.maxDeg t : ℝ) := by
          exact_mod_cast (UniformMultiHypergraph.maxDeg_mono hH'_le t).trans
            (restrictToSubtype_maxDeg_le H C t)
        have hdel := hDelta t ht2 hts
        have hEV_le : E / (Fintype.card V : ℝ) ≤ (H'.numEdges : ℝ) / (C.card : ℝ) :=
          div_le_div₀ hH'_pos_R.le hE_le_H' hC_pos hC_le_V
        calc (H'.maxDeg t : ℝ)
            ≤ (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card V : ℝ) :=
              hmono1.trans hdel
          _ = (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (E / (Fintype.card V : ℝ)) := by ring
          _ ≤ (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * ((H'.numEdges : ℝ) / (C.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hEV_le (by positivity)
          _ = 1 * ((q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (H'.numEdges : ℝ) / (C.card : ℝ)) := by
              ring
          _ ≤ K * ((q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (H'.numEdges : ℝ) / (C.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h1_le_K (by positivity)
          _ = K * (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * (H'.numEdges : ℝ) / (C.card : ℝ) := by
              ring
    rcases thm_main_simple hs hH'_ne hq_pos hK_pos hqC hH'_Delta with
      ⟨𝒮', f', g', hS'_card, hS'_cov, _⟩
    let indepC : Finset (Finset ↥C) :=
      (Finset.univ : Finset ↥C).powerset.filter (fun I' ↦ HC.IsIndep I')
    let 𝒞_C : Finset (Finset V) :=
      indepC.image (fun I' ↦ (g' I' ∪ f' (g' I')).map (subtypeEmb C))
    refine ⟨𝒞_C, ?_, ?_, ?_⟩
    · -- `(𝒞_C.card : ℝ) ≤ (𝒮'.card : ℝ) ≤ B`
      have hsub_img : 𝒞_C ⊆ 𝒮'.image (fun T ↦ (T ∪ f' T).map (subtypeEmb C)) := by
        intro D hD
        rcases Finset.mem_image.mp hD with ⟨I', hI'_mem, rfl⟩
        have hI'_HC : HC.IsIndep I' := (Finset.mem_filter.mp hI'_mem).2
        have hI'_H' : H'.IsIndep I' := hI'_HC.anti hH'_le
        exact Finset.mem_image_of_mem _ (hS'_cov I' hI'_H').1
      have hcard_le_S' : 𝒞_C.card ≤ 𝒮'.card :=
        (Finset.card_le_card hsub_img).trans Finset.card_image_le
      have hS'_B : (𝒮'.card : ℝ) ≤ B :=
        card_small_subsets_le_exp hq_pos hq_lt
          (by simpa using Finset.card_le_univ C) hS'_card
      exact (Nat.cast_le.mpr hcard_le_S').trans hS'_B
    · -- Coverage of `I ⊆ C` with `H.IsIndep I`
      intro I hI hIC
      rcases exists_map_subtypeEmb_of_subset hIC with ⟨I', hI'_map⟩
      have hI'_HC : HC.IsIndep I' := by
        intro e' he' he'I'
        exact hI (e'.map (subtypeEmb C)) he'
          ((Finset.map_subset_map.mpr he'I').trans_eq hI'_map)
      have hI'_mem : I' ∈ indepC :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I'), hI'_HC⟩
      have hI'_H' : H'.IsIndep I' := hI'_HC.anti hH'_le
      refine ⟨(g' I' ∪ f' (g' I')).map (subtypeEmb C), Finset.mem_image_of_mem _ hI'_mem, ?_⟩
      rw [← hI'_map, Finset.map_subset_map]
      exact (hS'_cov I' hI'_H').2.2.1
    · -- Shrinkage `|D| ≤ (1 - γ)|C|`
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨I', hI'_mem, rfl⟩
      have hI'_H' : H'.IsIndep I' := ((Finset.mem_filter.mp hI'_mem).2).anti hH'_le
      have hcov := hS'_cov I' hI'_H'
      have hg_le : ((g' I').card : ℝ) ≤ q * (C.card : ℝ) := by
        simpa [hcard_coe] using hS'_card (g' I') hcov.1
      have hf_le : ((f' (g' I')).card : ℝ) ≤
          (1 - (10 ^ 3 * (s : ℝ) ^ 4 * K)⁻¹) * (C.card : ℝ) := by
        simpa [hcard_coe] using hcov.2.2.2
      have hunion_nat : ((g' I' ∪ f' (g' I')).map (subtypeEmb C)).card ≤
          (g' I').card + (f' (g' I')).card := by
        rw [Finset.card_map]
        exact Finset.card_union_le _ _
      have hunion_R : (((g' I' ∪ f' (g' I')).map (subtypeEmb C)).card : ℝ) ≤
          ((g' I').card : ℝ) + ((f' (g' I')).card : ℝ) := by
        exact_mod_cast hunion_nat
      have hδ_eq : (10 ^ 3 * (s : ℝ) ^ 4 * K)⁻¹ = 5 * γ := by
        dsimp only [K, γ]
        field_simp [ne_of_gt hsR_pos, ne_of_gt hβ_pos]
        ring
      have hq_le_γ : q ≤ γ := by
        dsimp only [γ]
        rw [le_div_iff₀ (by positivity)]
        linarith
      rw [hδ_eq] at hf_le
      calc (((g' I' ∪ f' (g' I')).map (subtypeEmb C)).card : ℝ)
          ≤ q * (C.card : ℝ) + (1 - 5 * γ) * (C.card : ℝ) :=
            hunion_R.trans (add_le_add hg_le hf_le)
        _ = (1 + q - 5 * γ) * (C.card : ℝ) := by ring
        _ ≤ (1 - γ) * (C.card : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  -- Define totalized step operator on all `C : Finset V`.
  let stepContainers : Finset V → Finset (Finset V) := fun C ↦
    if hgood : IsGoodContainer C then {C} else Classical.choose (hstep_exists C hgood)
  let iterContainers : ℕ → Finset (Finset V) :=
    fun d ↦ Nat.rec ({Finset.univ}) (fun _ L ↦ L.biUnion stepContainers) d
  have hiter_zero : iterContainers 0 = {Finset.univ} := rfl
  have hiter_succ : ∀ d : ℕ, iterContainers (d + 1) = (iterContainers d).biUnion stepContainers :=
    fun _ ↦ rfl
  have hiter_spec : ∀ d : ℕ,
      ((iterContainers d).card : ℝ) ≤ B ^ d ∧
      (∀ I : Finset V, H.IsIndep I → ∃ C ∈ iterContainers d, I ⊆ C) ∧
      (∀ C ∈ iterContainers d,
        IsGoodContainer C ∨ (C.card : ℝ) ≤ (1 - γ) ^ d * (Fintype.card V : ℝ)) := by
    intro d
    induction d with
    | zero =>
      rw [hiter_zero]
      refine ⟨by simp, fun I _ ↦ ⟨Finset.univ, Finset.mem_singleton_self _, Finset.subset_univ I⟩,
        fun C hC ↦ Or.inr ?_⟩
      rw [Finset.mem_singleton.mp hC, Finset.card_univ, pow_zero, one_mul]
    | succ d ih =>
      rcases ih with ⟨hcard_d, hcov_d, hgood_d⟩
      rw [hiter_succ d]
      refine ⟨?_, ?_, ?_⟩
      · have hbi_nat : ((iterContainers d).biUnion stepContainers).card ≤
            ∑ C ∈ iterContainers d, (stepContainers C).card := Finset.card_biUnion_le
        have hbi_R : (((iterContainers d).biUnion stepContainers).card : ℝ) ≤
            ∑ C ∈ iterContainers d, ((stepContainers C).card : ℝ) := by
          exact_mod_cast hbi_nat
        have hstep_B : ∀ C : Finset V, ((stepContainers C).card : ℝ) ≤ B := by
          intro C
          dsimp only [stepContainers]
          split_ifs with hg
          · simpa using h1_le_B
          · exact (Classical.choose_spec (hstep_exists C hg)).1
        calc (((iterContainers d).biUnion stepContainers).card : ℝ)
            ≤ ∑ C ∈ iterContainers d, ((stepContainers C).card : ℝ) := hbi_R
          _ ≤ ∑ _C ∈ iterContainers d, B := Finset.sum_le_sum fun C _ ↦ hstep_B C
          _ = ((iterContainers d).card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ B ^ d * B := mul_le_mul_of_nonneg_right hcard_d (by positivity)
          _ = B ^ (d + 1) := (pow_succ B d).symm
      · intro I hI
        rcases hcov_d I hI with ⟨C, hC_mem, hIC⟩
        by_cases hg : IsGoodContainer C
        · refine ⟨C, Finset.mem_biUnion.mpr ⟨C, hC_mem, ?_⟩, hIC⟩
          simp [stepContainers, hg]
        · rcases (Classical.choose_spec (hstep_exists C hg)).2.1 I hI hIC with ⟨D, hD_mem, hID⟩
          refine ⟨D, Finset.mem_biUnion.mpr ⟨C, hC_mem, ?_⟩, hID⟩
          simpa [stepContainers, hg] using hD_mem
      · intro D hD
        rcases Finset.mem_biUnion.mp hD with ⟨C, hC_mem, hD_step⟩
        by_cases hg : IsGoodContainer C
        · simp only [stepContainers, hg, ↓reduceDIte, Finset.mem_singleton] at hD_step
          exact Or.inl (hD_step ▸ hg)
        · simp only [stepContainers, hg, ↓reduceDIte] at hD_step
          have hC_sz : (C.card : ℝ) ≤ (1 - γ) ^ d * (Fintype.card V : ℝ) := by
            rcases hgood_d C hC_mem with h1 | h2
            · exact absurd h1 hg
            · exact h2
          have hD_sz := (Classical.choose_spec (hstep_exists C hg)).2.2 D hD_step
          refine Or.inr ?_
          calc (D.card : ℝ)
              ≤ (1 - γ) * (C.card : ℝ) := hD_sz
            _ ≤ (1 - γ) * ((1 - γ) ^ d * (Fintype.card V : ℝ)) :=
                mul_le_mul_of_nonneg_left hC_sz (by linarith)
            _ = (1 - γ) ^ (d + 1) * (Fintype.card V : ℝ) := by
                rw [pow_succ']; ring
  -- Evaluate at `d_max = ⌊10⁴ s⁵ β⁻¹ log(1 / α)⌋ + 1`.
  set H_param : ℝ := 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (1 / α)
  let d_max : ℕ := Nat.floor H_param + 1
  rcases hiter_spec d_max with ⟨hcard_max, hcov_max, hgood_max⟩
  refine ⟨iterContainers d_max, ?_, hcov_max, ?_⟩
  · -- Cardinality bound at `d_max`
    have h1_lt_invα : 1 < 1 / α := one_lt_one_div hα_pos hα_lt
    have hlog_invα_pos : 0 < Real.log (1 / α) := Real.log_pos h1_lt_invα
    have hH_param_nn : 0 ≤ H_param := by
      dsimp only [H_param]
      positivity
    have hd_le_H1 : (d_max : ℝ) ≤ H_param + 1 := by
      dsimp only [d_max]
      push_cast
      linarith [Nat.floor_le hH_param_nn]
    have h1_le_coef : 1 ≤ 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ := by
      have hs5 : (1 : ℝ) ≤ (s : ℝ) ^ 5 := one_le_pow₀ hsR
      have hβ_inv : 1 < β⁻¹ := (one_lt_inv₀ hβ_pos).mpr hβ_lt
      nlinarith
    have hlog_e_div_α : Real.log (1 / α) + 1 = Real.log (Real.exp 1 / α) := by
      rw [one_div, Real.log_inv, Real.log_div (Real.exp_pos 1).ne' hα_pos.ne', Real.log_exp]
      ring
    have hd_le_target : (d_max : ℝ) ≤ 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) := by
      calc (d_max : ℝ)
          ≤ 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (1 / α) + 1 := hd_le_H1
        _ ≤ 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (1 / α) + 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ := by
            linarith
        _ = 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * (Real.log (1 / α) + 1) := by ring
        _ = 10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) := by rw [hlog_e_div_α]
    have hB_pow : B ^ d_max =
        Real.exp ((d_max : ℝ) * (q * Real.log (Real.exp 1 / q) * (Fintype.card V : ℝ))) := by
      dsimp only [B]
      rw [← Real.exp_nat_mul]
    calc ((iterContainers d_max).card : ℝ)
        ≤ B ^ d_max := hcard_max
      _ = Real.exp ((d_max : ℝ) * (q * Real.log (Real.exp 1 / q) * (Fintype.card V : ℝ))) :=
          hB_pow
      _ ≤ Real.exp ((10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α)) *
            (q * Real.log (Real.exp 1 / q) * (Fintype.card V : ℝ))) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hd_le_target (mul_pos hqlog_pos hV_pos).le)
      _ = Real.exp (10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) *
            q * Real.log (Real.exp 1 / q) * (Fintype.card V : ℝ)) := by
          congr 1
          ring
  · -- Every container at `d_max` is a good container
    intro C hC
    rcases hgood_max C hC with hgood | hsz
    · exact hgood
    · refine Or.inl ?_
      have hd_gt_H : H_param < (d_max : ℝ) := by
        dsimp only [d_max]
        exact_mod_cast Nat.lt_floor_add_one H_param
      have hγH : γ * H_param = Real.log (1 / α) := by
        dsimp only [γ, H_param]
        field_simp [ne_of_gt hsR_pos, ne_of_gt hβ_pos]
      have hγd_gt : Real.log (1 / α) < γ * (d_max : ℝ) := by
        rw [← hγH]
        exact mul_lt_mul_of_pos_left hd_gt_H hγ_pos
      have hpow_le_α : (1 - γ) ^ d_max ≤ α := by
        have h1 : (1 - γ) ^ d_max ≤ Real.exp (-(γ * (d_max : ℝ))) := by
          have hstep : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
          calc (1 - γ) ^ d_max ≤ (Real.exp (-γ)) ^ d_max :=
                pow_le_pow_left₀ (by linarith) hstep d_max
            _ = Real.exp ((d_max : ℝ) * (-γ)) := (Real.exp_nat_mul (-γ) d_max).symm
            _ = Real.exp (-(γ * (d_max : ℝ))) := by congr 1; ring
        have h2 : -(γ * (d_max : ℝ)) ≤ Real.log α := by
          rw [one_div, Real.log_inv] at hγd_gt
          linarith
        exact h1.trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hα_pos))
      exact hsz.trans (mul_le_mul_of_nonneg_right hpow_le_α (Nat.cast_nonneg _))

/-! ### 3. Canonical `TauCeti.UniformHypergraph` Specializations -/

/-- Specialization of `lemma_Delta_1_supersaturation` (Lemma 2.2) to
canonical simple `s`-uniform hypergraphs (`TauCeti.UniformHypergraph s V`). -/
theorem lemma_Delta_1_supersaturation_uniformHypergraph
    {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph s V) {β M : ℝ} (hβ : 0 < β) (hM : 0 < M)
    (hdense : ∀ W : Finset V,
      (1 - β) * (Fintype.card V : ℝ) ≤ (W.card : ℝ) → M ≤ ((H.induce W).edges.card : ℝ)) :
    ∃ H' : TauCeti.UniformHypergraph s V,
      H'.edges ⊆ H.edges ∧
      M ≤ (H'.edges.card : ℝ) ∧
      ∀ v : V,
        H'.degree v ≤ Nat.ceil ((s : ℝ) / β * (H'.edges.card : ℝ) / (Fintype.card V : ℝ)) := by
  have hdense' : ∀ W : Finset V,
      (1 - β) * (Fintype.card V : ℝ) ≤ (W.card : ℝ) →
        M ≤ (((UniformMultiHypergraph.ofUniformHypergraph H).induce W).numEdges : ℝ) := by
    intro W hW
    simpa using hdense W hW
  rcases lemma_Delta_1_supersaturation (UniformMultiHypergraph.ofUniformHypergraph H)
      hβ hM hdense' with ⟨G', hG'_le, hM_le, hG'_deg⟩
  let H' : TauCeti.UniformHypergraph s V :=
    ⟨H.edges.filter (fun e ↦ 0 < G'.mult e),
      fun e he ↦ H.edge_card e (Finset.mem_filter.mp he).1⟩
  have hG'_eq : UniformMultiHypergraph.ofUniformHypergraph H' = G' := by
    ext e
    simp only [UniformMultiHypergraph.ofUniformHypergraph_mult, H', Finset.mem_filter]
    have hle := hG'_le e
    rw [UniformMultiHypergraph.ofUniformHypergraph_mult] at hle
    by_cases heH : e ∈ H.edges
    · simp only [heH, ↓reduceIte, true_and] at hle ⊢
      rcases Nat.eq_zero_or_pos (G'.mult e) with h0 | hpos
      · simp [h0]
      · have h1 : G'.mult e = 1 := le_antisymm hle hpos
        simp [h1]
    · simp only [heH, ↓reduceIte, false_and] at hle ⊢
      exact (Nat.le_zero.mp hle).symm
  have hedges_eq : H'.edges.card = G'.numEdges := by
    rw [← hG'_eq, UniformMultiHypergraph.numEdges_ofUniformHypergraph]
  refine ⟨H', Finset.filter_subset _ _, by rwa [hedges_eq], fun v ↦ ?_⟩
  rw [hedges_eq, ← H'.codegree_singleton, ← UniformMultiHypergraph.deg_ofUniformHypergraph, hG'_eq]
  exact (G'.vdeg_le_maxDeg_one v).trans hG'_deg

/-- Specialization of `thm_main_packaged` (Theorem 1.6) to canonical simple
`s`-uniform hypergraphs (`TauCeti.UniformHypergraph s V`). -/
theorem thm_main_packaged_uniformHypergraph {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hs : 1 ≤ s) {H : TauCeti.UniformHypergraph s V} (hH : H.edges.Nonempty)
    {α β q E : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (hq_pos : 0 < q) (hq_lt : q < 1)
    (hVE : (Fintype.card V : ℝ) ≤ E)
    (hαβq : 10 ^ 9 * (s : ℝ) ^ 7 ≤ α * β * q * (Fintype.card V : ℝ))
    (hqβ : 10 ^ 4 * (s : ℝ) ^ 5 * q ≤ β)
    (hDelta : ∀ t : ℕ, 2 ≤ t → t ≤ s → ∀ T : Finset V, T.card = t →
      (H.codegree T : ℝ) ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card V : ℝ)) :
    ∃ 𝒞 : Finset (Finset V),
      (𝒞.card : ℝ) ≤
        Real.exp (10 ^ 4 * (s : ℝ) ^ 5 * β⁻¹ * Real.log (Real.exp 1 / α) *
          q * Real.log (Real.exp 1 / q) * (Fintype.card V : ℝ)) ∧
      (∀ I : Finset V, H.IsStrongIndep I → ∃ C ∈ 𝒞, I ⊆ C) ∧
      (∀ C ∈ 𝒞, (C.card : ℝ) ≤ α * (Fintype.card V : ℝ) ∨
        ∃ W ⊆ C, (1 - β) * (C.card : ℝ) ≤ (W.card : ℝ) ∧ ((H.induce W).edges.card : ℝ) < E) := by
  set H_multi := UniformMultiHypergraph.ofUniformHypergraph H
  have hH_ne : H_multi.IsNonempty :=
    (UniformMultiHypergraph.isNonempty_ofUniformHypergraph_iff H).mpr hH
  have hV_nn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hE_nn : 0 ≤ E := hV_nn.trans hVE
  have hDelta' : ∀ t : ℕ, 2 ≤ t → t ≤ s →
      (H_multi.maxDeg t : ℝ) ≤
        (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card V : ℝ) := by
    intro t ht2 hts
    have hrhs_nn : 0 ≤ (q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card V : ℝ) := by
      positivity
    have hle_floor : H_multi.maxDeg t ≤
        Nat.floor ((q / (10 ^ 6 * (s : ℝ) ^ 5)) ^ (t - 1) * E / (Fintype.card V : ℝ)) := by
      rw [H_multi.maxDeg_le_iff]
      intro T hT
      refine Nat.le_floor ?_
      rw [UniformMultiHypergraph.deg_ofUniformHypergraph]
      exact hDelta t ht2 hts T hT
    exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hrhs_nn)
  rcases thm_main_packaged hs hH_ne hα_pos hα_lt hβ_pos hβ_lt hq_pos hq_lt hVE hαβq hqβ hDelta'
    with ⟨𝒞, hcard, hcov, hgood⟩
  refine ⟨𝒞, hcard, fun I hI ↦ ?_, fun C hC ↦ ?_⟩
  · exact hcov I ((UniformMultiHypergraph.isIndep_ofUniformHypergraph_iff H I).mpr hI)
  · rcases hgood C hC with hsmall | ⟨W, hWC, hWcard, hWedges⟩
    · exact Or.inl hsmall
    · refine Or.inr ⟨W, hWC, hWcard, ?_⟩
      simpa [H_multi] using hWedges

end Papers.arxiv_1910_09208

end
