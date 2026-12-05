module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar, Balázs Patkós, Gregor Rus,
   Ismael G. Yero, "On general position sets in Cartesian products", arXiv:1907.04535,
   https://arxiv.org/abs/1907.04535. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04535.Preliminaries
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.Order.LiminfLimsup

/-!
# Hamming Bounds and Probabilistic Lower Bound for Cartesian Powers

This module formalizes the Hamming-graph bounds (`eq:Hamming`), the bad-triple probability `p(G)`
and box-power general position exponent `gp_□(G)`, and the first-moment probabilistic lower bound
(`thm:random`) from Section 5 of `arXiv:1907.04535`, under standard Lean axioms.

## Main declarations

- **Hamming graph bounds**: `Papers.arxiv_1907_04535.eq_hamming`,
  `Papers.arxiv_1907_04535.eq_hamming_two`,
  `Papers.arxiv_1907_04535.generalPositionNumber_completeGraph_boxProd`.
- **Bad-triple probability & box-power exponent**: `Papers.arxiv_1907_04535.badProb`,
  `Papers.arxiv_1907_04535.badProb_def`, `Papers.arxiv_1907_04535.badProb_eq_filter_card`,
  `Papers.arxiv_1907_04535.badProb_nonneg`, `Papers.arxiv_1907_04535.badProb_pos`,
  `Papers.arxiv_1907_04535.badProb_le`, `Papers.arxiv_1907_04535.badProb_le_one`,
  `Papers.arxiv_1907_04535.badProb_lt_one`, `Papers.arxiv_1907_04535.badProb_boxPower`,
  `Papers.arxiv_1907_04535.gpBoxLimsup`, `Papers.arxiv_1907_04535.gpBoxLimsup_def`,
  `Papers.arxiv_1907_04535.gpBoxLimsup_nonneg`,
  `Papers.arxiv_1907_04535.gpBoxLimsup_le_one`.
- **First-moment lower bound (`thm:random`)**:
  `Papers.arxiv_1907_04535.half_badProb_rpow_le_generalPositionNumber_boxPower`,
  `Papers.arxiv_1907_04535.tendsto_const_div_natCast_atTop`,
  `Papers.arxiv_1907_04535.logb_rpow_le_gpBoxLimsup_of_boxPower`,
  `Papers.arxiv_1907_04535.thm_random_gpBoxLimsup_ge`,
  `Papers.arxiv_1907_04535.thm_random_sharp_logb_ge`,
  `Papers.arxiv_1907_04535.thm_random`, `Papers.arxiv_1907_04535.thm_random_sharp`.

## Source correspondence

-  (`main.tex:1126-1128`): `eq_hamming`,
  `generalPositionNumber_completeGraph_boxProd`, `eq_hamming_two`.
- `p(G)` and `\gp_{\square}(G)` (`main.tex:1134-1135`): `badProb`, `gpBoxLimsup`.
-  (`main.tex:1140-1143`): `thm_random`, `thm_random_sharp`.

## Formalization Notes

None for the Hamming bound and Theorem ; see `README.md#formalization-notes`
for the star-graph formulas in `CartesianPowers.lean`.
-/

public section

namespace Papers.arxiv_1907_04535

open SimpleGraph

/-! ### 1. Hamming Graph Bound and Two-Factor Sharpness -/

section Hamming

private lemma dist_completeGraph {V : Type*} (u v : V) [DecidableEq V] :
    (completeGraph V).dist u v = if u = v then 0 else 1 := by
  split_ifs with huv
  · subst huv; simp
  · rw [dist_eq_one_iff_adj]; exact huv

/-- Hamming graph lower bound: for factor sizes `n i ≥ 2`, the general position number of
`K_{n 0} □ ⋯ □ K_{n (k-1)}` is at least `(∑ i, n i) - k`. -/
theorem eq_hamming {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i : Fin k, 2 ≤ n i) :
    (∑ i : Fin k, n i) - k ≤
      (piBoxProd fun i : Fin k ↦ completeGraph (Fin (n i))).generalPositionNumber := by
  classical
  let H := piBoxProd fun i : Fin k ↦ completeGraph (Fin (n i))
  have hconn : ∀ i : Fin k, (completeGraph (Fin (n i))).Connected := fun i ↦ by
    have : Nonempty (Fin (n i)) := ⟨⟨0, by have := hn i; omega⟩⟩
    exact connected_top
  have hHconn : H.Connected := Connected.piBoxProd hconn
  let base : ∀ i : Fin k, Fin (n i) := fun i ↦ ⟨0, by have := hn i; omega⟩
  let ι := Σ i : Fin k, {j : Fin (n i) // j ≠ base i}
  let embed : ι → (∀ i : Fin k, Fin (n i)) := fun p ↦ Function.update base p.1 p.2.1
  have hinj : Function.Injective embed := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have h1 : embed ⟨i₁, j₁⟩ i₁ = embed ⟨i₂, j₂⟩ i₁ := congrFun heq i₁
    by_cases hi : i₁ = i₂
    · subst hi; simp only [embed, Function.update_self] at h1
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext h1))
    · simp only [embed, Function.update_self, Function.update_of_ne hi] at h1
      exact False.elim (j₁.2 h1)
  have hdist : ∀ p q : ι, p ≠ q →
      H.dist (embed p) (embed q) = if p.1 = q.1 then 1 else 2 := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq
    rw [dist_piBoxProd hconn]
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁.1 ≠ j₂.1 := fun heq ↦ hpq (Sigma.ext rfl (heq_of_eq (Subtype.ext heq)))
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Finset.sum_eq_single i₁]
      · simp [embed, dist_completeGraph, hj]
      · intro t _ ht; simp [embed, Function.update_of_ne ht]
      · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h))]
      rw [← Finset.sum_sdiff (Finset.subset_univ ({i₁, i₂} : Finset (Fin k)))]
      have hzero :
          ∑ t ∈ Finset.univ \ ({i₁, i₂} : Finset (Fin k)),
            (completeGraph (Fin (n t))).dist (embed ⟨i₁, j₁⟩ t) (embed ⟨i₂, j₂⟩ t) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, not_or, true_and] at ht
          simp [embed, Function.update_of_ne ht.1, Function.update_of_ne ht.2]
      rw [hzero, zero_add, Finset.sum_pair hi]
      simp [embed, Function.update_self, Function.update_of_ne hi,
        Function.update_of_ne (Ne.symm hi), dist_completeGraph, j₁.2, j₂.2.symm]
  let S : Finset (∀ i : Fin k, Fin (n i)) := Finset.univ.image embed
  have hSgp : H.IsGeneralPositionSet (S : Set (∀ i : Fin k, Fin (n i))) := by
    rw [hHconn.preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt]
    intro u v w hu hv hw huv huw hvw
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, S] at hu hv hw
    obtain ⟨p, rfl⟩ := hu; obtain ⟨q, rfl⟩ := hv; obtain ⟨r, rfl⟩ := hw
    rw [hdist p q (fun h ↦ huv (congrArg embed h)),
      hdist p r (fun h ↦ huw (congrArg embed h)),
      hdist r q (fun h ↦ hvw (congrArg embed h).symm)]
    by_cases hpq1 : p.1 = q.1 <;> by_cases hpr1 : p.1 = r.1 <;>
      by_cases hrq1 : r.1 = q.1 <;> simp_all
  have hcard : S.card = (∑ i : Fin k, n i) - k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sigma]
    have hsub : ∀ i : Fin k, Fintype.card {j : Fin (n i) // j ≠ base i} = n i - 1 := fun i ↦ by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    simp_rw [hsub]
    have hsum : (∑ i : Fin k, (n i - 1)) + k = ∑ i : Fin k, n i := by
      calc (∑ i : Fin k, (n i - 1)) + k
          = (∑ i : Fin k, (n i - 1)) + ∑ _ : Fin k, 1 := by simp
        _ = ∑ i : Fin k, (n i - 1 + 1) := Finset.sum_add_distrib.symm
        _ = ∑ i : Fin k, n i := Finset.sum_congr rfl fun i _ ↦ by have := hn i; omega
    omega
  exact hcard ▸ hSgp.card_le_generalPositionNumber

private lemma card_lt_two_add_ge_two_le {α γ : Type*} [Fintype γ]
    [DecidableEq γ] (S : Finset α) (f : α → γ) :
    (S.filter fun p ↦ (S.filter fun q ↦ f q = f p).card < 2).card +
      (Finset.univ.filter fun c : γ ↦ 2 ≤ (S.filter fun q ↦ f q = c).card).card ≤
      Fintype.card γ := by
  classical
  let B := S.filter fun p ↦ (S.filter fun q ↦ f q = f p).card < 2
  let K := Finset.univ.filter fun c : γ ↦ 2 ≤ (S.filter fun q ↦ f q = c).card
  have hinj : Set.InjOn f (B : Set α) := fun p hp q hq hpq ↦ by
    rw [Finset.mem_coe] at hp hq
    by_contra hne
    have hsub : ({p, q} : Finset α) ⊆ S.filter fun x ↦ f x = f p := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, rfl⟩
      · rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, hpq.symm⟩
    have hle2 : 2 ≤ (S.filter fun x ↦ f x = f p).card :=
      (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have := (Finset.mem_filter.mp hp).2
    omega
  have hdisj : Disjoint (B.image f) K := Finset.disjoint_left.mpr fun c hc hK ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    have := (Finset.mem_filter.mp hp).2
    have := (Finset.mem_filter.mp hK).2
    omega
  calc B.card + K.card
      = (B.image f).card + K.card := by rw [Finset.card_image_of_injOn hinj]
    _ = ((B.image f) ∪ K).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Fintype.card γ := Finset.card_le_univ _

private lemma generalPositionNumber_completeGraph_boxProd_le {n₁ n₂ : ℕ}
    (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂) :
    (completeGraph (Fin n₁) □ completeGraph (Fin n₂)).generalPositionNumber ≤ n₁ + n₂ - 2 := by
  classical
  let G := completeGraph (Fin n₁) □ completeGraph (Fin n₂)
  have hconn₁ : (completeGraph (Fin n₁)).Connected :=
    @connected_top (Fin n₁) ⟨⟨0, by omega⟩⟩
  have hconn₂ : (completeGraph (Fin n₂)).Connected :=
    @connected_top (Fin n₂) ⟨⟨0, by omega⟩⟩
  have hGconn : G.Connected := hconn₁.boxProd hconn₂
  obtain ⟨S₀, hS₀, hS₀card⟩ := G.exists_isGeneralPositionSet_ncard_eq
  let S : Finset (Fin n₁ × Fin n₂) := S₀.toFinset
  have hScard : S.card = G.generalPositionNumber := by
    rw [← hS₀card, Set.ncard_eq_toFinset_card' S₀]
  have hS : G.IsGeneralPositionSet (S : Set (Fin n₁ × Fin n₂)) := by simpa [S] using hS₀
  rw [← hScard]
  let R : Finset (Fin n₁) := Finset.univ.filter fun a ↦ 2 ≤ (S.filter fun p ↦ p.1 = a).card
  let C : Finset (Fin n₂) := Finset.univ.filter fun b ↦ 2 ≤ (S.filter fun p ↦ p.2 = b).card
  let S_R : Finset (Fin n₁ × Fin n₂) := S.filter fun p ↦ p.1 ∈ R
  let S_C : Finset (Fin n₁ × Fin n₂) := S.filter fun p ↦ p.2 ∈ C
  let S_M : Finset (Fin n₁ × Fin n₂) := S \ (S_R ∪ S_C)
  have hdist : ∀ x y : Fin n₁ × Fin n₂,
      G.dist x y = (if x.1 = y.1 then 0 else 1) + (if x.2 = y.2 then 0 else 1) := fun x y ↦ by
    rw [hconn₁.dist_boxProd_eq hconn₂, dist_completeGraph, dist_completeGraph]
  have hno_both : ∀ {a b}, (a, b) ∈ S → a ∈ R → b ∈ C → False := by
    intro a b hab haR hbC
    have hmemR : (a, b) ∈ S.filter fun p ↦ p.1 = a := Finset.mem_filter.mpr ⟨hab, rfl⟩
    have hRne : ((S.filter fun p ↦ p.1 = a).erase (a, b)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hmemR]
      have := (Finset.mem_filter.mp haR).2; omega
    have hmemC : (a, b) ∈ S.filter fun p ↦ p.2 = b := Finset.mem_filter.mpr ⟨hab, rfl⟩
    have hCne : ((S.filter fun p ↦ p.2 = b).erase (a, b)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hmemC]
      have := (Finset.mem_filter.mp hbC).2; omega
    obtain ⟨⟨a', b'⟩, hp'⟩ := hRne
    obtain ⟨⟨a'', b''⟩, hp''⟩ := hCne
    simp only [Finset.mem_erase, Finset.mem_filter] at hp' hp''
    obtain ⟨hne1, hmem1, ha'⟩ := hp'
    obtain ⟨hne2, hmem2, hb''⟩ := hp''
    have hb' : b' ≠ b := fun heq ↦ hne1 (Prod.ext ha' heq)
    have ha'' : a'' ≠ a := fun heq ↦ hne2 (Prod.ext heq hb'')
    have hgp := (hGconn.preconnected.isGeneralPositionSet_iff_dist_ne.mp hS)
      (Finset.mem_coe.mpr hmem1) (Finset.mem_coe.mpr hmem2) (Finset.mem_coe.mpr hab)
      (fun h ↦ hb' (congrArg Prod.snd h).symm)
      (fun h ↦ ha'' (congrArg Prod.fst h).symm)
    apply hgp
    rw [hdist, hdist, hdist, ha', hb'']
    simp [ha''.symm, hb']
  have hdisjRC : Disjoint S_R S_C := Finset.disjoint_left.mpr fun ⟨_, _⟩ hR hC ↦
    hno_both (Finset.mem_filter.mp hR).1 (Finset.mem_filter.mp hR).2 (Finset.mem_filter.mp hC).2
  have hpart : S.card = S_R.card + S_C.card + S_M.card := by
    have hunion : S_R ∪ S_C ⊆ S := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    have hsum : (S_R ∪ S_C).card + S_M.card = S.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hunion]
    rw [← hsum, Finset.card_union_of_disjoint hdisjRC]
  have hsnd_bound : S_R.card + S_M.card + C.card ≤ n₂ := by
    have hsub : S \ S_C = S_R ∪ S_M := by
      ext p; simp only [S_R, S_C, S_M, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
      tauto
    have hcard_eq : (S \ S_C).card = S_R.card + S_M.card := by
      rw [hsub, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hp hM ↦
        (Finset.mem_sdiff.mp hM).2 (Finset.mem_union_left _ hp))]
    have hsub_le : (S \ S_C).card ≤
        (S.filter fun p ↦ (S.filter fun q ↦ q.2 = p.2).card < 2).card :=
      Finset.card_le_card fun p hp ↦ by
        rw [Finset.mem_sdiff] at hp
        exact Finset.mem_filter.mpr ⟨hp.1, not_le.mp fun hle ↦ hp.2
          (Finset.mem_filter.mpr ⟨hp.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)⟩
    have hle := card_lt_two_add_ge_two_le S Prod.snd
    simp only [Fintype.card_fin] at hle
    change _ + C.card ≤ n₂ at hle
    omega
  have hfst_bound : S_C.card + S_M.card + R.card ≤ n₁ := by
    have hsub : S \ S_R = S_C ∪ S_M := by
      ext p; simp only [S_R, S_C, S_M, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
      tauto
    have hcard_eq : (S \ S_R).card = S_C.card + S_M.card := by
      rw [hsub, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hp hM ↦
        (Finset.mem_sdiff.mp hM).2 (Finset.mem_union_right _ hp))]
    have hsub_le : (S \ S_R).card ≤
        (S.filter fun p ↦ (S.filter fun q ↦ q.1 = p.1).card < 2).card :=
      Finset.card_le_card fun p hp ↦ by
        rw [Finset.mem_sdiff] at hp
        exact Finset.mem_filter.mpr ⟨hp.1, not_le.mp fun hle ↦ hp.2
          (Finset.mem_filter.mpr ⟨hp.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)⟩
    have hle := card_lt_two_add_ge_two_le S Prod.fst
    simp only [Fintype.card_fin] at hle
    change _ + R.card ≤ n₁ at hle
    omega
  by_cases hbig : 2 ≤ R.card + C.card + S_M.card
  · omega
  · rcases Nat.eq_zero_or_pos R.card with hR0 | _
    · have hSR0 : S_R.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun p _ hpR ↦ by rw [Finset.card_eq_zero.mp hR0] at hpR; simp at hpR)
      rcases Nat.eq_zero_or_pos C.card with hC0 | _
      · have hSC0 : S_C.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun p _ hpC ↦ by rw [Finset.card_eq_zero.mp hC0] at hpC; simp at hpC)
        omega
      · omega
    · have hC0 : C.card = 0 := by omega
      have hSC0 : S_C.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun p _ hpC ↦ by rw [Finset.card_eq_zero.mp hC0] at hpC; simp at hpC)
      omega

private def piBoxProdFin2CompleteIso (n : Fin 2 → ℕ) :
    (piBoxProd fun i : Fin 2 ↦ completeGraph (Fin (n i))) ≃g
      (completeGraph (Fin (n 0)) □ completeGraph (Fin (n 1))) where
  toFun x := (x 0, x 1)
  invFun p i := if h : i = 0 then h ▸ p.1 else (Fin.eq_one_of_ne_zero i h) ▸ p.2
  left_inv x := funext fun i ↦ by fin_cases i <;> simp
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, boxProd_adj, piBoxProd_adj, completeGraph_eq_top, top_adj, ne_eq]
    constructor
    · rintro (⟨hxy0, hxy1⟩ | ⟨hxy1, hxy0⟩)
      · exact ⟨0, hxy0, fun j hj ↦ by fin_cases j <;> simp_all⟩
      · exact ⟨1, hxy1, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · rintro ⟨i, hi, heq⟩
      fin_cases i
      · exact Or.inl ⟨hi, heq 1 (by decide)⟩
      · exact Or.inr ⟨hi, heq 0 (by decide)⟩

/-- Sharpness of the Hamming bound on `piBoxProd` for `k = 2`. -/
theorem eq_hamming_two {n : Fin 2 → ℕ} (hn : ∀ i : Fin 2, 2 ≤ n i) :
    (piBoxProd fun i : Fin 2 ↦ completeGraph (Fin (n i))).generalPositionNumber =
      n 0 + n 1 - 2 := by
  rw [(piBoxProdFin2CompleteIso n).generalPositionNumber_eq]
  refine le_antisymm (generalPositionNumber_completeGraph_boxProd_le (hn 0) (hn 1)) ?_
  rw [← (piBoxProdFin2CompleteIso n).generalPositionNumber_eq]
  simpa [Fin.sum_univ_two] using eq_hamming (k := 2) hn

/-- Sharpness of the Hamming bound on the Cartesian product of two complete graphs:
`gp(K_{n₁} □ K_{n₂}) = n₁ + n₂ - 2` for `n₁, n₂ ≥ 2`. -/
theorem generalPositionNumber_completeGraph_boxProd {n₁ n₂ : ℕ} (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂) :
    (completeGraph (Fin n₁) □ completeGraph (Fin n₂)).generalPositionNumber = n₁ + n₂ - 2 := by
  let n : Fin 2 → ℕ := ![n₁, n₂]
  change (completeGraph (Fin (n 0)) □ completeGraph (Fin (n 1))).generalPositionNumber =
    n₁ + n₂ - 2
  rw [← (piBoxProdFin2CompleteIso n).generalPositionNumber_eq]
  exact eq_hamming_two fun i ↦ by fin_cases i <;> assumption

end Hamming

/-! ### 2. Bad-Triple Probability `p(G)` and Box-Power Exponent `gp_□(G)` -/

section ProbabilityAndLimsup

/-- The probability `p(G)` that a uniformly random ordered triple `(x, y, z) ∈ V(G)^3` satisfies
`G.edist y z = G.edist y x + G.edist x z`. -/
@[expose] noncomputable def badProb {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ({t : V × V × V | G.edist t.2.1 t.2.2 = G.edist t.2.1 t.1 + G.edist t.1 t.2.2}.ncard : ℝ) /
    (Fintype.card V : ℝ) ^ 3

/-- Definitional expansion of `badProb`. -/
theorem badProb_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    badProb G =
      ({t : V × V × V | G.edist t.2.1 t.2.2 = G.edist t.2.1 t.1 + G.edist t.1 t.2.2}.ncard : ℝ) /
        (Fintype.card V : ℝ) ^ 3 :=
  rfl

/-- Finset cardinality form of `badProb`. -/
theorem badProb_eq_filter_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun t : V × V × V ↦
      G.edist t.2.1 t.2.2 = G.edist t.2.1 t.1 + G.edist t.1 t.2.2] :
    badProb G =
      ((Finset.univ.filter fun t : V × V × V ↦
        G.edist t.2.1 t.2.2 = G.edist t.2.1 t.1 + G.edist t.1 t.2.2).card : ℝ) /
        (Fintype.card V : ℝ) ^ 3 := by
  rw [badProb_def]
  congr 2
  have hset :
      ({t : V × V × V | G.edist t.2.1 t.2.2 = G.edist t.2.1 t.1 + G.edist t.1 t.2.2} :
        Set (V × V × V)) =
      ((Finset.univ.filter fun t : V × V × V ↦
        G.edist t.2.1 t.2.2 = G.edist t.2.1 t.1 + G.edist t.1 t.2.2 : Finset (V × V × V)) :
        Set (V × V × V)) := by
    ext t; simp
  rw [hset, Set.ncard_coe_finset]

/-- `badProb G` is always nonnegative. -/
theorem badProb_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 ≤ badProb G := by
  rw [badProb_def]; positivity

/-- For any finite nonempty graph, `0 < badProb G`. -/
theorem badProb_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < badProb G := by
  classical
  rw [badProb_eq_filter_card]
  have hV : 0 < Fintype.card V := Fintype.card_pos
  refine div_pos ?_ (by positivity)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(v₀, v₀, v₀), by simp⟩)

/-- Excluding triples `(x, y, y)` with `x ≠ y` gives
`badProb G ≤ 1 - (|V(G)| - 1) / |V(G)|^2`. -/
theorem badProb_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    badProb G ≤ 1 - ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [badProb_def, h0]
  · rw [badProb_eq_filter_card]
    let bad := Finset.univ.filter fun t : V × V × V ↦
      G.edist t.2.1 t.2.2 = G.edist t.2.1 t.1 + G.edist t.1 t.2.2
    let good := (Finset.univ : Finset V).offDiag.image fun p ↦ (p.1, p.2, p.2)
    have hdisj : Disjoint bad good := Finset.disjoint_left.mpr fun _ hbad hgood ↦ by
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hgood
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, G.edist_self] at hbad
      rw [Finset.mem_offDiag] at hxy
      exact (fun hz ↦ hxy.2.2 (edist_eq_zero_iff.mp hz).symm) (add_eq_zero.mp hbad.symm).1
    have hgood_card : good.card = Fintype.card V * (Fintype.card V - 1) := by
      rw [Finset.card_image_of_injective _ fun p q hpq ↦
          Prod.ext (Prod.mk.inj hpq).1 (Prod.mk.inj (Prod.mk.inj hpq).2).1,
        Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]
    have hbad_le : bad.card + Fintype.card V * (Fintype.card V - 1) ≤ (Fintype.card V) ^ 3 := by
      rw [← hgood_card, ← Finset.card_union_of_disjoint hdisj]
      calc (bad ∪ good).card ≤ Fintype.card (V × V × V) := Finset.card_le_univ _
        _ = (Fintype.card V) ^ 3 := by simp [Fintype.card_prod, pow_three]
    have hcast :
        (bad.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 -
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have h1 : (bad.card : ℝ) + (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ≤
          (Fintype.card V : ℝ) ^ 3 := by exact_mod_cast hbad_le
      rw [Nat.cast_sub hpos] at h1
      simp only [Nat.cast_one] at h1
      linarith
    have hV : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
    rw [div_le_iff₀ (by positivity)]
    calc (bad.card : ℝ)
        ≤ (Fintype.card V : ℝ) ^ 3 - (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := hcast
      _ = (1 - ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2) *
          (Fintype.card V : ℝ) ^ 3 := by field_simp [hV.ne']

/-- Upper bound `badProb G ≤ 1`. -/
theorem badProb_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) : badProb G ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [badProb_def, h0]
  · have hle := badProb_le G
    have hV1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hpos
      linarith
    have hdiv : 0 ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 := by positivity
    linarith

/-- For any finite graph on at least `2` vertices, `badProb G < 1`. -/
theorem badProb_lt_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) : badProb G < 1 := by
  have hle := badProb_le G
  have hV : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hpos : 0 < ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 := by
    apply div_pos <;> nlinarith
  linarith

/-- Bad-triple probability multiplies over Cartesian box powers of connected graphs:
`badProb (boxPower n G) = badProb G ^ n`. -/
theorem badProb_boxPower {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (n : ℕ) :
    badProb (boxPower n G) = badProb G ^ n := by
  classical
  rw [badProb_eq_filter_card, badProb_eq_filter_card]
  have hHconn : (boxPower n G).Connected := boxPower_connected hG
  let badG : Finset (V × V × V) := Finset.univ.filter fun t ↦
    G.edist t.2.1 t.2.2 = G.edist t.2.1 t.1 + G.edist t.1 t.2.2
  let badH : Finset ((Fin n → V) × (Fin n → V) × (Fin n → V)) :=
    Finset.univ.filter fun t ↦
      (boxPower n G).edist t.2.1 t.2.2 =
        (boxPower n G).edist t.2.1 t.1 + (boxPower n G).edist t.1 t.2.2
  have htri : ∀ i : Fin n, ∀ x y z : Fin n → V,
      G.dist (y i) (z i) ≤ G.dist (y i) (x i) + G.dist (x i) (z i) := fun i x y z ↦ by
    rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, (hG (y i) (z i)).coe_dist_eq_edist,
      (hG (y i) (x i)).coe_dist_eq_edist, (hG (x i) (z i)).coe_dist_eq_edist]
    exact G.edist_triangle
  have hmem_iff : ∀ t : (Fin n → V) × (Fin n → V) × (Fin n → V),
      t ∈ badH ↔ ∀ i : Fin n, (t.1 i, t.2.1 i, t.2.2 i) ∈ badG := by
    intro ⟨x, y, z⟩
    simp only [badH, badG, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← (hHconn y z).coe_dist_eq_edist, ← (hHconn y x).coe_dist_eq_edist,
      ← (hHconn x z).coe_dist_eq_edist, ← Nat.cast_add, Nat.cast_inj]
    simp_rw [boxPower_def, dist_piBoxProd (fun _ ↦ hG)]
    rw [← Finset.sum_add_distrib, Finset.sum_eq_sum_iff_of_le (fun i _ ↦ htri i x y z)]
    refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
    · have hi := h i (Finset.mem_univ i)
      rw [← (hG (y i) (z i)).coe_dist_eq_edist, ← (hG (y i) (x i)).coe_dist_eq_edist,
        ← (hG (x i) (z i)).coe_dist_eq_edist, ← Nat.cast_add, Nat.cast_inj]
      exact hi
    · have hi := h i
      rw [← (hG (y i) (z i)).coe_dist_eq_edist, ← (hG (y i) (x i)).coe_dist_eq_edist,
        ← (hG (x i) (z i)).coe_dist_eq_edist, ← Nat.cast_add, Nat.cast_inj] at hi
      exact hi
  have hcard_eq : badH.card = badG.card ^ n := by
    have hbij : badH.card = (Fintype.piFinset fun _ : Fin n ↦ badG).card :=
      Finset.card_bij (fun t _ i ↦ (t.1 i, t.2.1 i, t.2.2 i))
        (fun t ht ↦ Fintype.mem_piFinset.mpr fun i ↦ (hmem_iff t).mp ht i)
        (fun _ _ _ _ heq ↦ by
          ext i <;> first
            | exact congrArg (fun f ↦ (f i).1) heq
            | exact congrArg (fun f ↦ (f i).2.1) heq
            | exact congrArg (fun f ↦ (f i).2.2) heq)
        (fun f hf ↦ ⟨(fun i ↦ (f i).1, fun i ↦ (f i).2.1, fun i ↦ (f i).2.2),
          (hmem_iff _).mpr fun i ↦ Fintype.mem_piFinset.mp hf i, rfl⟩)
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (badH.card : ℝ) / (Fintype.card (Fin n → V) : ℝ) ^ 3 =
    ((badG.card : ℝ) / (Fintype.card V : ℝ) ^ 3) ^ n
  rw [hcard_eq, Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

/-- The asymptotic logarithmic general-position exponent
`gp_□(G) = limsup_{n → ∞} log_{|V(G)|}(gp(G^{□ n})) / n`. -/
@[expose] noncomputable def gpBoxLimsup {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦
      Real.logb (Fintype.card V : ℝ)
        ((SimpleGraph.boxPower n G).generalPositionNumber : ℝ) / (n : ℝ))
    Filter.atTop

/-- Definitional expansion of `gpBoxLimsup`. -/
theorem gpBoxLimsup_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    gpBoxLimsup G =
      Filter.limsup
        (fun n : ℕ ↦
          Real.logb (Fintype.card V : ℝ)
            ((SimpleGraph.boxPower n G).generalPositionNumber : ℝ) / (n : ℝ))
        Filter.atTop :=
  rfl

private lemma one_le_gp_boxPower {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) (n : ℕ) :
    1 ≤ (SimpleGraph.boxPower n G).generalPositionNumber := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  simpa using (SimpleGraph.isGeneralPositionSet_singleton (boxPower n G)
    (fun _ : Fin n ↦ Classical.arbitrary V)).ncard_le_generalPositionNumber

private lemma gpBoxRatio_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) (n : ℕ) :
    0 ≤ Real.logb (Fintype.card V : ℝ)
      ((SimpleGraph.boxPower n G).generalPositionNumber : ℝ) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  · have hb : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hcard
    exact div_nonneg (Real.logb_nonneg hb (by exact_mod_cast one_le_gp_boxPower G hcard n))
      (Nat.cast_nonneg n)

private lemma gpBoxRatio_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) (n : ℕ) :
    Real.logb (Fintype.card V : ℝ)
      ((SimpleGraph.boxPower n G).generalPositionNumber : ℝ) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := one_le_gp_boxPower G hcard n
    have hle : (SimpleGraph.boxPower n G).generalPositionNumber ≤ (Fintype.card V) ^ n := by
      calc (SimpleGraph.boxPower n G).generalPositionNumber
          ≤ Nat.card (Fin n → V) := (boxPower n G).generalPositionNumber_le_card
        _ = (Fintype.card V) ^ n := by
            rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    have hgp_pos : (0 : ℝ) < ((boxPower n G).generalPositionNumber : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h1)
    have hb : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hcard
    have hleR : ((boxPower n G).generalPositionNumber : ℝ) ≤ (Fintype.card V : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hle
    have hlog : Real.logb (Fintype.card V : ℝ) ((boxPower n G).generalPositionNumber : ℝ) ≤
        (n : ℝ) := by
      calc Real.logb (Fintype.card V : ℝ) ((boxPower n G).generalPositionNumber : ℝ)
          ≤ Real.logb (Fintype.card V : ℝ) ((Fintype.card V : ℝ) ^ (n : ℝ)) :=
            Real.logb_le_logb_of_le hb hgp_pos hleR
        _ = (n : ℝ) := Real.logb_rpow (by linarith) (by linarith)
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr hlog

private lemma isBoundedUnder_gpBoxRatio {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦
        Real.logb (Fintype.card V : ℝ)
          ((SimpleGraph.boxPower n G).generalPositionNumber : ℝ) / (n : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, fun n ↦ gpBoxRatio_le_one G hcard n⟩

private lemma isCoboundedUnder_gpBoxRatio {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦
        Real.logb (Fintype.card V : ℝ)
          ((SimpleGraph.boxPower n G).generalPositionNumber : ℝ) / (n : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) fun n ↦ gpBoxRatio_nonneg G hcard n

/-- For any finite graph on at least `2` vertices, `0 ≤ gpBoxLimsup G`. -/
theorem gpBoxLimsup_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) : 0 ≤ gpBoxLimsup G := by
  rw [gpBoxLimsup_def, ← Filter.limsup_const (f := (Filter.atTop : Filter ℕ)) (0 : ℝ)]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ gpBoxRatio_nonneg G hcard n)
    (Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) fun _ ↦ le_rfl)
    (isBoundedUnder_gpBoxRatio G hcard)

/-- For any finite graph on at least `2` vertices, `gpBoxLimsup G ≤ 1`. -/
theorem gpBoxLimsup_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) : gpBoxLimsup G ≤ 1 := by
  rw [gpBoxLimsup_def, ← Filter.limsup_const (f := (Filter.atTop : Filter ℕ)) (1 : ℝ)]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ gpBoxRatio_le_one G hcard n)
    (isCoboundedUnder_gpBoxRatio G hcard) (Filter.isBoundedUnder_of ⟨1, fun _ ↦ le_rfl⟩)

end ProbabilityAndLimsup

/-! ### 3. First-Moment Probabilistic Lower Bound (`thm:random`) -/

section FirstMoment

private lemma card_allDistinct_fin (M : ℕ) :
    (Finset.univ.filter fun t : Fin M × Fin M × Fin M ↦
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2).card = M * (M - 1) * (M - 2) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hfib : ∀ a : Fin M,
      (∑ p : Fin M × Fin M, if a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2 then 1 else 0) =
        (M - 1) * (M - 2) := fun a ↦ by
    rw [Fintype.sum_prod_type]
    have hb : ∀ b : Fin M,
        (∑ c : Fin M, if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) =
          if b = a then 0 else M - 2 := fun b ↦ by
      by_cases hba : b = a
      · simp [hba]
      · simp only [hba, ↓reduceIte, ne_eq, Ne.symm hba, not_false_eq_true, true_and]
        rw [← Finset.card_filter]
        have hsub : (Finset.univ.filter fun c : Fin M ↦ a ≠ c ∧ b ≠ c) =
            (Finset.univ.erase a).erase b := by ext c; simp [ne_comm, and_comm]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
    simp_rw [hb, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have hne : (Finset.univ.filter fun b : Fin M ↦ ¬ b = a) = Finset.univ.erase a := by
      ext b; simp
    rw [hne, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private lemma exists_le_of_sum_le_card_mul {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (B : ℝ) (hsum : ∑ x : α, g x ≤ B * (Fintype.card α : ℝ)) :
    ∃ x : α, g x ≤ B := by
  by_contra hno
  push Not at hno
  have h1 : B * (Fintype.card α : ℝ) = ∑ _x : α, B := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h2 : ∑ _x : α, B < ∑ x : α, g x :=
    Finset.sum_lt_sum (fun x _ ↦ le_of_lt (hno x))
      ⟨Classical.arbitrary α, Finset.mem_univ _, hno _⟩
  linarith

private lemma exists_fin_fun_badTriples_le {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) {M : ℕ} (hM : 2 ≤ M)
    (hbound : ((M : ℝ) - 1) * ((M : ℝ) - 2) * badProb H ≤ 1) :
    ∃ f : Fin M → W,
      (((Finset.univ.filter fun t : Fin M × Fin M × Fin M ↦
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2 ∧
            H.edist (f t.2.1) (f t.2.2) =
              H.edist (f t.2.1) (f t.1) + H.edist (f t.1) (f t.2.2)).card : ℝ) ≤
        (M : ℝ) / 2) := by
  classical
  let idxTriples : Finset (Fin M × Fin M × Fin M) :=
    Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2
  let allDistinct : Finset (Fin M × Fin M × Fin M) :=
    Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let badTriples (f : Fin M → W) : Finset (Fin M × Fin M × Fin M) :=
    idxTriples.filter fun t ↦
      H.edist (f t.2.1) (f t.2.2) = H.edist (f t.2.1) (f t.1) + H.edist (f t.1) (f t.2.2)
  have hbad_eq : ∀ f : Fin M → W,
      (Finset.univ.filter fun t : Fin M × Fin M × Fin M ↦
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2 ∧
          H.edist (f t.2.1) (f t.2.2) =
            H.edist (f t.2.1) (f t.1) + H.edist (f t.1) (f t.2.2)) = badTriples f := by
    intro f; ext t
    simp only [badTriples, idxTriples, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  simp_rw [hbad_eq]
  rcases Nat.eq_or_lt_of_le hM with rfl | hM3
  · refine ⟨fun _ ↦ Classical.arbitrary W, ?_⟩
    have hemp : idxTriples = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨a, b, c⟩ ht ↦ by
      simp only [idxTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    simp [badTriples, hemp]
  · have hidx_le : 2 * idxTriples.card ≤ M * (M - 1) * (M - 2) := by
      let S1 := allDistinct.filter fun t ↦ t.2.1 < t.2.2
      let S2 := allDistinct.filter fun t ↦ t.2.2 < t.2.1
      have hS1 : S1.card = idxTriples.card := by
        congr 1; ext ⟨a, b, c⟩
        simp only [S1, allDistinct, idxTriples, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨h1, h2, _⟩, hlt⟩ ↦ ⟨h1, h2, hlt⟩,
          fun ⟨h1, h2, hlt⟩ ↦ ⟨⟨h1, h2, ne_of_lt hlt⟩, hlt⟩⟩
      have hS2 : S2.card = idxTriples.card :=
        Finset.card_bij (fun t _ ↦ (t.1, t.2.2, t.2.1))
          (fun ⟨_, _, _⟩ ht ↦ by
            simp only [S2, allDistinct, idxTriples, Finset.mem_filter, Finset.mem_univ,
              true_and] at ht ⊢
            exact ⟨ht.1.2.1, ht.1.1, ht.2⟩)
          (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ heq ↦ by
            simp only [Prod.mk.injEq] at heq; ext <;> simp [heq])
          (fun ⟨a, b, c⟩ ht ↦ by
            simp only [idxTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            refine ⟨(a, c, b), ?_, rfl⟩
            simp only [S2, allDistinct, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨ht.2.1, ht.1, ne_of_gt ht.2.2⟩, ht.2.2⟩)
      have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun t ht1 ht2 ↦
        lt_asymm (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2
      calc 2 * idxTriples.card = S1.card + S2.card := by rw [hS1, hS2, two_mul]
        _ = (S1 ∪ S2).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ allDistinct.card := Finset.card_le_card (Finset.union_subset
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        _ = M * (M - 1) * (M - 2) := card_allDistinct_fin M
    let badW : Finset (W × W × W) := Finset.univ.filter fun v ↦
      H.edist v.2.1 v.2.2 = H.edist v.2.1 v.1 + H.edist v.1 v.2.2
    have hfiber : ∀ t ∈ idxTriples,
        (Finset.univ.filter fun f : Fin M → W ↦
          H.edist (f t.2.1) (f t.2.2) =
            H.edist (f t.2.1) (f t.1) + H.edist (f t.1) (f t.2.2)).card =
          badW.card * (Fintype.card W) ^ (M - 3) := by
      intro t ht
      simp only [idxTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨h12, h13, h23lt⟩ := ht
      have h23 : t.2.1 ≠ t.2.2 := ne_of_lt h23lt
      let rest := {i : Fin M // i ≠ t.1 ∧ i ≠ t.2.1 ∧ i ≠ t.2.2}
      have hrest_card : Fintype.card rest = M - 3 := by
        have hsub : ({t.1, t.2.1, t.2.2} : Finset (Fin M)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        have heq : Fintype.card rest =
            (Finset.univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin M))).card := by
          rw [Fintype.card_subtype]; congr 1; ext i; simp [not_or]
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hsub]
      let e : {f : Fin M → W // H.edist (f t.2.1) (f t.2.2) =
            H.edist (f t.2.1) (f t.1) + H.edist (f t.1) (f t.2.2)} ≃
          {v : W × W × W // H.edist v.2.1 v.2.2 = H.edist v.2.1 v.1 + H.edist v.1 v.2.2} ×
            (rest → W) :=
        { toFun := fun f ↦ (⟨(f.1 t.1, f.1 t.2.1, f.1 t.2.2), f.2⟩, fun i ↦ f.1 i.1)
          invFun := fun ⟨v, g⟩ ↦
            ⟨fun i ↦ if hi1 : i = t.1 then v.1.1
                else if hi2 : i = t.2.1 then v.1.2.1
                else if hi3 : i = t.2.2 then v.1.2.2
                else g ⟨i, ⟨hi1, hi2, hi3⟩⟩,
              by simp [h12.symm, h13.symm, h23.symm, v.2]⟩
          left_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by
            dsimp only
            split_ifs with hi1 hi2 hi3
            · rw [hi1]
            · rw [hi2]
            · rw [hi3]
            · rfl
          right_inv := fun ⟨⟨⟨v1, v2, v3⟩, hv⟩, g⟩ ↦ by
            ext1
            · apply Subtype.ext; dsimp; simp [h12.symm, h13.symm, h23.symm]
            · funext ⟨i, hi1, hi2, hi3⟩; simp [hi1, hi2, hi3] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
        Fintype.card_subtype, Fintype.card_fun, hrest_card]
    have hsum_eq :
        (∑ f : Fin M → W, (badTriples f).card) =
          idxTriples.card * badW.card * (Fintype.card W) ^ (M - 3) := by
      calc (∑ f : Fin M → W, (badTriples f).card)
          = ∑ f : Fin M → W, ∑ t ∈ idxTriples,
              if H.edist (f t.2.1) (f t.2.2) =
                H.edist (f t.2.1) (f t.1) + H.edist (f t.1) (f t.2.2)
              then 1 else 0 := Finset.sum_congr rfl fun f _ ↦ Finset.card_filter _ _
        _ = ∑ t ∈ idxTriples, ∑ f : Fin M → W,
              if H.edist (f t.2.1) (f t.2.2) =
                H.edist (f t.2.1) (f t.1) + H.edist (f t.1) (f t.2.2)
              then 1 else 0 := Finset.sum_comm
        _ = ∑ t ∈ idxTriples, badW.card * (Fintype.card W) ^ (M - 3) :=
            Finset.sum_congr rfl fun t ht ↦ by rw [← Finset.card_filter]; exact hfiber t ht
        _ = idxTriples.card * badW.card * (Fintype.card W) ^ (M - 3) := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    have hbadW_eq : (badW.card : ℝ) = badProb H * (Fintype.card W : ℝ) ^ 3 := by
      rw [badProb_eq_filter_card]
      have hW : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      change (badW.card : ℝ) =
        ((badW.card : ℝ) / (Fintype.card W : ℝ) ^ 3) * (Fintype.card W : ℝ) ^ 3
      rw [div_mul_cancel₀ _ (by positivity)]
    have hsum_le :
        ∑ f : Fin M → W, ((badTriples f).card : ℝ) ≤
          ((M : ℝ) / 2) * (Fintype.card (Fin M → W) : ℝ) := by
      have hcast : (∑ f : Fin M → W, ((badTriples f).card : ℝ)) =
          (idxTriples.card : ℝ) * (badW.card : ℝ) * (Fintype.card W : ℝ) ^ (M - 3) := by
        exact_mod_cast hsum_eq
      have hidxR : (idxTriples.card : ℝ) ≤ (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) / 2 := by
        have h2 : (2 : ℝ) * (idxTriples.card : ℝ) ≤
            (M : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ) := by exact_mod_cast hidx_le
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h2
        push_cast at h2; linarith
      have hWpow : (Fintype.card W : ℝ) ^ 3 * (Fintype.card W : ℝ) ^ (M - 3) =
          (Fintype.card W : ℝ) ^ M := by rw [← pow_add]; congr 1; omega
      have hbp_nonneg : 0 ≤ badProb H := badProb_nonneg H
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      calc ∑ f : Fin M → W, ((badTriples f).card : ℝ)
          = (idxTriples.card : ℝ) * badProb H *
              ((Fintype.card W : ℝ) ^ 3 * (Fintype.card W : ℝ) ^ (M - 3)) := by
            rw [hcast, hbadW_eq]; ring
        _ = (idxTriples.card : ℝ) * badProb H * (Fintype.card W : ℝ) ^ M := by rw [hWpow]
        _ ≤ ((M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) / 2) * badProb H *
              (Fintype.card W : ℝ) ^ M := by gcongr
        _ = ((M : ℝ) / 2) * (((M : ℝ) - 1) * ((M : ℝ) - 2) * badProb H) *
              (Fintype.card W : ℝ) ^ M := by ring
        _ ≤ ((M : ℝ) / 2) * 1 * (Fintype.card W : ℝ) ^ M := by gcongr
        _ = ((M : ℝ) / 2) * (Fintype.card W : ℝ) ^ M := by ring
    exact exists_le_of_sum_le_card_mul (fun f ↦ ((badTriples f).card : ℝ)) ((M : ℝ) / 2) hsum_le

/-- Finite-`n` probabilistic lower bound from the first-moment deletion argument:
for every connected finite graph `G` on at least `2` vertices and every `n : ℕ`,
`(1 / 2) * badProb G ^ (-n / 2) ≤ gp(G^{□ n})`. -/
theorem half_badProb_rpow_le_generalPositionNumber_boxPower {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (n : ℕ) :
    (1 / 2 : ℝ) * (badProb G) ^ (-(n : ℝ) / 2) ≤
      ((SimpleGraph.boxPower n G).generalPositionNumber : ℝ) := by
  classical
  have hv : Nonempty V := hG.nonempty
  have hp_pos : 0 < badProb G := badProb_pos G
  have hp_le1 : badProb G ≤ 1 := badProb_le_one G
  let X : ℝ := (badProb G) ^ (-(n : ℝ) / 2)
  have hX_ge1 : 1 ≤ X := by
    have hnonpos : -(n : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa [X] using Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp_pos hp_le1 hnonpos
  let M : ℕ := Nat.floor X + 1
  have hM_ge2 : 2 ≤ M := by
    have hfl : 1 ≤ Nat.floor X := Nat.floor_pos.mpr hX_ge1
    omega
  have hX_lt_M : X < (M : ℝ) := by simpa [M] using Nat.lt_floor_add_one X
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := one_le_gp_boxPower G hcard 0
    have h1R : (1 : ℝ) ≤ ((boxPower 0 G).generalPositionNumber : ℝ) := by exact_mod_cast h1
    rw [show (badProb G) ^ (-(0 : ℕ) / 2 : ℝ) = 1 by simp]
    linarith
  · by_cases hM4 : M ≤ 4
    · have hcard2 : 2 ≤ Fintype.card (Fin n → V) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        calc 2 ≤ Fintype.card V := hcard
          _ = Fintype.card V ^ 1 := (pow_one _).symm
          _ ≤ Fintype.card V ^ n := Nat.pow_le_pow_right (by omega) hn
      have hgp2 : 2 ≤ (boxPower n G).generalPositionNumber := by
        obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (Fin n → V))
        have hpair := SimpleGraph.isGeneralPositionSet_pair (boxPower n G) u v
        have hnc : ({u, v} : Set (Fin n → V)).ncard = 2 := Set.ncard_pair huv
        linarith [hpair.ncard_le_generalPositionNumber]
      have h2R : (2 : ℝ) ≤ ((boxPower n G).generalPositionNumber : ℝ) := by exact_mod_cast hgp2
      have hMR : (M : ℝ) ≤ 4 := by exact_mod_cast hM4
      linarith
    · have hM5 : 5 ≤ M := by omega
      let H := boxPower n G
      have hH_conn : H.Connected := boxPower_connected hG
      have : Nonempty (Fin n → V) := hH_conn.nonempty
      have hM1 : (M : ℝ) - 1 ≤ X := by
        have hfl : (Nat.floor X : ℝ) ≤ X := Nat.floor_le (by positivity)
        have hcast : ((M : ℝ) - 1) = (Nat.floor X : ℝ) := by simp [M]
        linarith
      have hM2_nonneg : 0 ≤ (M : ℝ) - 2 := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
        linarith
      have hprod : ((M : ℝ) - 1) * ((M : ℝ) - 2) ≤ X * X :=
        mul_le_mul hM1 (by linarith) hM2_nonneg (by positivity)
      have hXX : X * X = (badProb H)⁻¹ := by
        rw [badProb_boxPower hG n]
        simp only [X]
        rw [← Real.rpow_add hp_pos, show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring,
          Real.rpow_neg hp_pos.le, Real.rpow_natCast]
      have hbp_pos : 0 < badProb H := badProb_pos H
      have hbound : ((M : ℝ) - 1) * ((M : ℝ) - 2) * badProb H ≤ 1 :=
        calc ((M : ℝ) - 1) * ((M : ℝ) - 2) * badProb H
            ≤ (badProb H)⁻¹ * badProb H := by gcongr; exact hprod.trans_eq hXX
          _ = 1 := inv_mul_cancel₀ hbp_pos.ne'
      obtain ⟨f, hf⟩ := exists_fin_fun_badTriples_le H hM_ge2 hbound
      let badTriples := Finset.univ.filter fun t : Fin M × Fin M × Fin M ↦
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2 ∧
          H.edist (f t.2.1) (f t.2.2) = H.edist (f t.2.1) (f t.1) + H.edist (f t.1) (f t.2.2)
      let R : Finset (Fin M) := badTriples.image Prod.fst
      let I : Finset (Fin M) := Finset.univ \ R
      have hR_le : (R.card : ℝ) ≤ (M : ℝ) / 2 :=
        (Nat.cast_le.mpr Finset.card_image_le).trans hf
      have hR_nat : 2 * R.card ≤ M := by
        have : (2 : ℝ) * (R.card : ℝ) ≤ (M : ℝ) := by linarith
        exact_mod_cast this
      have hI_card : I.card = M - R.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
      have hI_ge3 : 3 ≤ I.card := by omega
      have hI_no_bad : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, a ≠ b → a ≠ c → b ≠ c →
          H.edist (f b) (f c) ≠ H.edist (f b) (f a) + H.edist (f a) (f c) := by
        intro a ha b hb c hc hab hac hbc heq
        apply (Finset.mem_sdiff.mp ha).2
        rcases lt_or_gt_of_ne hbc with hlt | hlt
        · exact Finset.mem_image.mpr ⟨(a, b, c), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hab, hac, hlt, heq⟩, rfl⟩
        · have heq' : H.edist (f c) (f b) = H.edist (f c) (f a) + H.edist (f a) (f b) := by
            rw [H.edist_comm (u := f c) (v := f b), H.edist_comm (u := f c) (v := f a),
              H.edist_comm (u := f a) (v := f b), add_comm, heq]
          exact Finset.mem_image.mpr ⟨(a, c, b), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hac, hab, hlt, heq'⟩, rfl⟩
      have hinj : Set.InjOn f I := fun a ha b hb heq ↦ by
        by_contra hab
        have hI_erase : ((I.erase a).erase b).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩),
            Finset.card_erase_of_mem ha]
          omega
        obtain ⟨c, hc⟩ := hI_erase
        simp only [Finset.mem_erase] at hc
        apply hI_no_bad a ha b hb c hc.2.2 hab hc.2.1.symm hc.1.symm
        rw [heq, H.edist_self, zero_add]
      have hIgp : H.IsGeneralPositionSet ((I.image f : Finset (Fin n → V)) : Set (Fin n → V)) := by
        rw [isGeneralPositionSet_iff_edist_ne]
        intro u v x hu hv hw _ hxu hxv heq
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv hw
        obtain ⟨b, hb, rfl⟩ := hu; obtain ⟨c, hc, rfl⟩ := hv; obtain ⟨a, ha, rfl⟩ := hw
        have hab : a ≠ b := fun h ↦ hxu (congrArg f h)
        have hac : a ≠ c := fun h ↦ hxv (congrArg f h)
        by_cases hbc : b = c
        · subst hbc
          rw [H.edist_self] at heq
          have hfx : H.edist (f b) (f a) ≠ 0 := fun h ↦ hxu (edist_eq_zero_iff.mp h).symm
          exact hfx (add_eq_zero.mp heq.symm).1
        · exact hI_no_bad a ha b hb c hc hab hac hbc heq
      have hcard_le : I.card ≤ H.generalPositionNumber := by
        rw [← Finset.card_image_of_injOn hinj]
        exact hIgp.card_le_generalPositionNumber
      have hIR : (M : ℝ) / 2 ≤ (I.card : ℝ) := by
        have h2IR : (M : ℝ) ≤ 2 * (I.card : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * I.card)
        linarith
      have hgpR : (I.card : ℝ) ≤ (H.generalPositionNumber : ℝ) := by exact_mod_cast hcard_le
      linarith

/-- Any sequence `c / n` converges to `0` at `Filter.atTop`. -/
theorem tendsto_const_div_natCast_atTop (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Transfer from a finite-`n` exponential lower bound `(1/2) * p ^ (-n / 2) ≤ gp(G^{□ n})` to
`log_{|V(G)|}(p^{-1/2}) ≤ gp_□(G)`. -/
theorem logb_rpow_le_gpBoxLimsup_of_boxPower {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) {p : ℝ} (hp : 0 < p)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) * p ^ (-(n : ℝ) / 2) ≤ ((boxPower n G).generalPositionNumber : ℝ)) :
    Real.logb (Fintype.card V : ℝ) (p ^ (-(1 / 2 : ℝ))) ≤ gpBoxLimsup G := by
  have hb : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hcard
  let L : ℝ := Real.logb (Fintype.card V : ℝ) (p ^ (-(1 / 2 : ℝ)))
  have hle_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        Real.logb (Fintype.card V : ℝ) (1 / 2 : ℝ) / (n : ℝ) + L ≤
          Real.logb (Fintype.card V : ℝ)
            ((SimpleGraph.boxPower n G).generalPositionNumber : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) * p ^ (-(n : ℝ) / 2) := by positivity
    have hlog_le := Real.logb_le_logb_of_le hb hpow_pos (hbound n hn)
    have hpow_eq : p ^ (-(n : ℝ) / 2) = (p ^ (-(1 / 2 : ℝ))) ^ (n : ℝ) := by
      rw [← Real.rpow_mul hp.le]; congr 1; ring
    have hlog_lhs :
        Real.logb (Fintype.card V : ℝ) ((1 / 2 : ℝ) * p ^ (-(n : ℝ) / 2)) =
          Real.logb (Fintype.card V : ℝ) (1 / 2 : ℝ) + (n : ℝ) * L := by
      rw [hpow_eq, Real.logb_mul (by norm_num) (by positivity),
        Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
    rw [hlog_lhs] at hlog_le
    calc Real.logb (Fintype.card V : ℝ) (1 / 2 : ℝ) / (n : ℝ) + L
        = (Real.logb (Fintype.card V : ℝ) (1 / 2 : ℝ) + (n : ℝ) * L) / (n : ℝ) := by
          field_simp [hn_pos.ne']
      _ ≤ Real.logb (Fintype.card V : ℝ)
            ((SimpleGraph.boxPower n G).generalPositionNumber : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hn_pos.le
  have htend :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.logb (Fintype.card V : ℝ) (1 / 2 : ℝ) / (n : ℝ) + L)
        Filter.atTop (nhds L) := by
    simpa using (tendsto_const_div_natCast_atTop (Real.logb (Fintype.card V : ℝ) (1 / 2 : ℝ))).add
      tendsto_const_nhds
  change L ≤ gpBoxLimsup G
  rw [← htend.limsup_eq, gpBoxLimsup_def]
  exact Filter.limsup_le_limsup hle_ev htend.isCoboundedUnder_le (isBoundedUnder_gpBoxRatio G hcard)

/-- First-moment probabilistic lower bound: for a connected finite graph `G`
on at least `2` vertices, `log_{|V(G)|}(p(G)^{-1/2}) ≤ gp_□(G)`. -/
theorem thm_random_gpBoxLimsup_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    Real.logb (Fintype.card V : ℝ) (badProb G ^ (-(1 / 2 : ℝ))) ≤ gpBoxLimsup G :=
  have : Nonempty V := hG.nonempty
  logb_rpow_le_gpBoxLimsup_of_boxPower hcard (badProb_pos G)
    fun n _ ↦ half_badProb_rpow_le_generalPositionNumber_boxPower hG hcard n

/-- Sharper analytic lower bound on `log_{|V(G)|}(p(G)^{-1/2})` retaining the factor `1/2`:
`1 - (1/2) * log_{|V(G)|}(|V(G)|^2 - |V(G)| + 1) ≤ log_{|V(G)|}(p(G)^{-1/2})`. -/
theorem thm_random_sharp_logb_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    1 - (1 / 2 : ℝ) * Real.logb (Fintype.card V : ℝ)
        ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1) ≤
      Real.logb (Fintype.card V : ℝ) (badProb G ^ (-(1 / 2 : ℝ))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hb : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hN : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hden_pos : 0 < (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1 := by nlinarith
  have hbp_pos : 0 < badProb G := badProb_pos G
  have hVne : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hbp_le : badProb G ≤
      ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1) / (Fintype.card V : ℝ) ^ 2 := by
    have h1 := badProb_le G
    have hrew : 1 - ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 =
        ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1) / (Fintype.card V : ℝ) ^ 2 := by
      field_simp [hVne]; ring
    linarith
  have hinv_ge :
      (Fintype.card V : ℝ) ^ 2 / ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1) ≤
        (badProb G)⁻¹ := by
    rw [div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hbp_le (inv_nonneg.mpr hbp_pos.le)
    rw [inv_mul_cancel₀ hbp_pos.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (Fintype.card V : ℝ) ^ 2)
    calc (Fintype.card V : ℝ) ^ 2 = 1 * (Fintype.card V : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ ((badProb G)⁻¹ * (((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1) /
            (Fintype.card V : ℝ) ^ 2)) * (Fintype.card V : ℝ) ^ 2 := hmul2
      _ = (badProb G)⁻¹ * ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1) := by
            field_simp [hVne]
  have hlog_inv := Real.logb_le_logb_of_le hb (by positivity) hinv_ge
  have hlog_rhs :
      Real.logb (Fintype.card V : ℝ) (badProb G ^ (-(1 / 2 : ℝ))) =
        (1 / 2 : ℝ) * Real.logb (Fintype.card V : ℝ) (badProb G)⁻¹ := by
    rw [Real.rpow_neg hbp_pos.le, ← Real.inv_rpow hbp_pos.le,
      Real.logb_rpow_eq_mul_logb_of_pos (inv_pos.mpr hbp_pos)]
  have hlog_lhs :
      Real.logb (Fintype.card V : ℝ)
          ((Fintype.card V : ℝ) ^ 2 / ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1)) =
        2 - Real.logb (Fintype.card V : ℝ)
          ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1) := by
    rw [Real.logb_div (by positivity) hden_pos.ne']
    have h2 : ((Fintype.card V : ℝ) ^ 2) = (Fintype.card V : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h2, Real.logb_rpow (by linarith) (by linarith)]
  rw [hlog_rhs]
  linarith

/-- Lower bound from the paper:
`1 - log_{|V(G)|}(|V(G)|^2 - |V(G)| + 1) ≤ log_{|V(G)|}(p(G)^{-1/2}) ≤ gp_□(G)`. -/
theorem thm_random {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    1 - Real.logb (Fintype.card V : ℝ)
        ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1) ≤
        Real.logb (Fintype.card V : ℝ) (badProb G ^ (-(1 / 2 : ℝ))) ∧
      Real.logb (Fintype.card V : ℝ) (badProb G ^ (-(1 / 2 : ℝ))) ≤ gpBoxLimsup G := by
  have hN : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hb : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hlog_nonneg := Real.logb_nonneg hb (by nlinarith : (1 : ℝ) ≤
    (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1)
  have hsharp := thm_random_sharp_logb_ge G hcard
  exact ⟨by linarith, thm_random_gpBoxLimsup_ge hG hcard⟩

/-- Sharper form of  retaining the `1/2` factor on the logarithmic error term. -/
theorem thm_random_sharp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    1 - (1 / 2 : ℝ) * Real.logb (Fintype.card V : ℝ)
        ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 1) ≤
        Real.logb (Fintype.card V : ℝ) (badProb G ^ (-(1 / 2 : ℝ))) ∧
      Real.logb (Fintype.card V : ℝ) (badProb G ^ (-(1 / 2 : ℝ))) ≤ gpBoxLimsup G :=
  ⟨thm_random_sharp_logb_ge G hcard, thm_random_gpBoxLimsup_ge hG hcard⟩

end FirstMoment

end Papers.arxiv_1907_04535
