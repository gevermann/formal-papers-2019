module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxin Zhou, Fan Zhang, Xuemin Lin,
   Wenjie Zhang, Chen Chen, "K-Core Maximization through Edge Additions", arXiv:1906.12334,
   https://arxiv.org/abs/1906.12334. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_12334.MaxCoverage

import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Pairing

/-!
# Feige's $(1 - 1/e + \varepsilon)$-Inapproximability of Maximum Coverage

This module proves the soundness analysis of Feige's $r$-hyperedge hypergrid reduction (Feige 1998)
and derives `GapMaxCoverage_npHard` unconditionally under standard Lean axioms from
`exists_biRegular_GapLabelCover_npHard` and `MaxCoverage.lean`.

## Main results

* `Papers.arxiv_1906_12334.GapMaxCoverage_npHard`: for every `0 < ε` with
  `1 - Real.exp (-1) + ε < 1`, `GapMaxCoverage 1 (1 - Real.exp (-1) + ε)` is
  `PromiseProblem.NPHard`.
-/

public section

namespace Papers.arxiv_1906_12334

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Finset Turing.MultiTapeTM

section SoundnessAnalysis

private lemma card_filter_list_eq_countP {α : Type*} (p : α → Bool) (l : List α) :
    #{i : Fin l.length | p (l.get i) = true} = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ← ih]
    change #{i : Fin (l.length + 1) | p ((a :: l).get i) = true} = _
    rw [Fin.card_filter_univ_succ', add_comm]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr

private lemma getElem_flatMap_map {α β γ : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → γ)
    (hl₂ : 0 < l₂.length) (i : ℕ) (hi : i < (l₁.flatMap fun u ↦ l₂.map fun a ↦ f u a).length) :
    ∃ (hu : i / l₂.length < l₁.length) (ha : i % l₂.length < l₂.length),
      (l₁.flatMap fun u ↦ l₂.map fun a ↦ f u a)[i]'hi =
        f (l₁[i / l₂.length]'hu) (l₂[i % l₂.length]'ha) := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons u rest ih =>
    simp only [List.flatMap_cons] at hi ⊢
    by_cases hlt : i < l₂.length
    · have hdiv : i / l₂.length = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % l₂.length = i := Nat.mod_eq_of_lt hlt
      refine ⟨by simp [hdiv], by omega, ?_⟩
      rw [List.getElem_append_left (by simp [hlt])]
      simp [hdiv, hmod]
    · have hlen_l : (l₂.map fun a ↦ f u a).length = l₂.length := List.length_map _
      have hi' : i - l₂.length < (rest.flatMap fun u' ↦ l₂.map fun a ↦ f u' a).length := by
        rw [List.length_append, hlen_l] at hi; omega
      obtain ⟨hu', ha', heq'⟩ := ih (i - l₂.length) hi'
      have hdiv : i / l₂.length = (i - l₂.length) / l₂.length + 1 := by
        rw [Nat.div_eq_sub_div hl₂ (by omega)]
      have hmod : i % l₂.length = (i - l₂.length) % l₂.length := by
        rw [Nat.mod_eq_sub_mod (by omega)]
      refine ⟨by simp [hdiv]; omega, by omega, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_l, heq', hdiv, hmod, List.getElem_cons_succ]

/-- Summing a function of a single coordinate `t j` over all `r`-tuples `t : Fin r → S`. -/
private lemma sum_piFinset_coord {α : Type*} {r : ℕ} (S : Finset α) (j : Fin r) (f : α → ℕ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin r ↦ S), f (t j) =
      (#S) ^ (r - 1) * ∑ a ∈ S, f a := by
  classical
  let Rest := Fintype.piFinset (fun _ : {i : Fin r // i ≠ j} ↦ S)
  let Φ : (Fin r → α) → α × ({i : Fin r // i ≠ j} → α) := fun t ↦ (t j, fun i ↦ t i.1)
  have hsum_bij : ∑ t ∈ Fintype.piFinset (fun _ : Fin r ↦ S), f (t j) =
      ∑ p ∈ S ×ˢ Rest, f p.1 := by
    refine Finset.sum_bij (fun t _ ↦ Φ t) (fun t ht ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_)
      (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Fintype.mem_piFinset] at ht
      exact Finset.mem_product.mpr ⟨ht j, Fintype.mem_piFinset.mpr fun i ↦ ht i.1⟩
    · have h1 : t₁ j = t₂ j := congrArg Prod.fst heq
      have h2 : (fun i : {i : Fin r // i ≠ j} ↦ t₁ i.1) = (fun i ↦ t₂ i.1) :=
        congrArg Prod.snd heq
      funext i
      by_cases hij : i = j
      · exact hij ▸ h1
      · exact congrFun h2 ⟨i, hij⟩
    · rcases Finset.mem_product.mp hp with ⟨ha, ht'⟩
      rw [Fintype.mem_piFinset] at ht'
      refine ⟨fun i ↦ if hi : i = j then p.1 else p.2 ⟨i, hi⟩,
        Fintype.mem_piFinset.mpr fun i ↦ ?_,
        Prod.ext (by dsimp only [Φ]; simp) (funext fun i ↦ by dsimp only [Φ]; simp [i.2])⟩
      split_ifs with hi
      · exact ha
      · exact ht' ⟨i, hi⟩
  rw [hsum_bij, Finset.sum_product_right]
  dsimp only
  rw [Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Fintype.card_piFinset]
  have hcard_sub : Fintype.card {i : Fin r // i ≠ j} = r - 1 := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun i : Fin r ↦ i ≠ j) = Finset.univ.erase j := by
      ext i; simp [Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  simp [hcard_sub]

/-- Counting `r`-tuples `t : Fin r → S` satisfying a binary predicate on two distinct coordinates
`j₁ ≠ j₂` multiplies the pair count in `S ×ˢ S` by `(#S) ^ (r - 2)`. -/
private lemma card_piFinset_pair_filter {α : Type*} {r : ℕ}
    (S : Finset α) {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) (P : α → α → Prop) [DecidableRel P] :
    #((Fintype.piFinset (fun _ : Fin r ↦ S)).filter fun t ↦ P (t j₁) (t j₂)) =
      (#S) ^ (r - 2) * #((S ×ˢ S).filter fun p ↦ P p.1 p.2) := by
  classical
  let Rest := Fintype.piFinset (fun _ : {i : Fin r // i ≠ j₁ ∧ i ≠ j₂} ↦ S)
  let Φ : (Fin r → α) → (α × α) × ({i : Fin r // i ≠ j₁ ∧ i ≠ j₂} → α) :=
    fun t ↦ ((t j₁, t j₂), fun i ↦ t i.1)
  have hcard_bij : #((Fintype.piFinset (fun _ : Fin r ↦ S)).filter fun t ↦ P (t j₁) (t j₂)) =
      #(((S ×ˢ S).filter fun p ↦ P p.1 p.2) ×ˢ Rest) := by
    refine Finset.card_bij (fun t _ ↦ Φ t) (fun t ht ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_)
      (fun q hq ↦ ?_)
    · rcases Finset.mem_filter.mp ht with ⟨htpi, hP⟩
      rw [Fintype.mem_piFinset] at htpi
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨htpi j₁, htpi j₂⟩, hP⟩,
        Fintype.mem_piFinset.mpr fun i ↦ htpi i.1⟩
    · have h1 : t₁ j₁ = t₂ j₁ := congrArg (fun q ↦ q.1.1) heq
      have h2 : t₁ j₂ = t₂ j₂ := congrArg (fun q ↦ q.1.2) heq
      have h3 : (fun i : {i : Fin r // i ≠ j₁ ∧ i ≠ j₂} ↦ t₁ i.1) = (fun i ↦ t₂ i.1) :=
        congrArg Prod.snd heq
      funext i
      by_cases h1i : i = j₁
      · exact h1i ▸ h1
      · by_cases h2i : i = j₂
        · exact h2i ▸ h2
        · exact congrFun h3 ⟨i, h1i, h2i⟩
    · rcases Finset.mem_product.mp hq with ⟨hp, hrest⟩
      rcases Finset.mem_filter.mp hp with ⟨hpS, hP⟩
      rcases Finset.mem_product.mp hpS with ⟨h1S, h2S⟩
      rw [Fintype.mem_piFinset] at hrest
      refine ⟨fun i ↦ if h1i : i = j₁ then q.1.1 else if h2i : i = j₂ then q.1.2
          else q.2 ⟨i, h1i, h2i⟩,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩, ?_⟩
      · split_ifs with h1i h2i
        · exact h1S
        · exact h2S
        · exact hrest ⟨i, h1i, h2i⟩
      · simp [hne.symm, hP]
      · exact Prod.ext
          (Prod.ext (by dsimp only [Φ]; simp) (by dsimp only [Φ]; simp [hne.symm]))
          (funext fun i ↦ by dsimp only [Φ]; simp [i.2.1, i.2.2])
  rw [hcard_bij, Finset.card_product, mul_comm]
  congr 1
  rw [Fintype.card_piFinset]
  have hcard_sub : Fintype.card {i : Fin r // i ≠ j₁ ∧ i ≠ j₂} = r - 2 := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun i : Fin r ↦ i ≠ j₁ ∧ i ≠ j₂) =
        Finset.univ \ ({j₁, j₂} : Finset (Fin r)) := by
      ext i; simp [Finset.mem_sdiff]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hne]
  simp [hcard_sub]

/-- Exact coordinate marginal over all `r`-hyperedges of a bi-regular Label Cover graph. -/
private lemma sum_hyperedge_src_eq {β γ : Type} {g : Cslib.PCP.Encoded.Graph (β → γ)}
    {r dL dR : ℕ} (hwf : g.WellFormed)
    (hleft : ∀ u, (∃ e ∈ g.edges, e.src = u) → g.edges.countP (fun e ↦ e.src == u) = dL)
    (hright : ∀ v, (∃ e ∈ g.edges, e.dst = v) → g.edges.countP (fun e ↦ e.dst == v) = dR)
    (j : Fin r) (f : ℕ → ℕ) :
    ∑ h ∈ hyperedgeFinset g r, f (g.edges[h.2 j]).src =
      dL * dR ^ (r - 1) * ∑ u ∈ (activeLeft g).toFinset, f u := by
  classical
  let V := (activeRight g).toFinset
  let U := (activeLeft g).toFinset
  let inc : ℕ → Finset (Fin g.edges.length) := fun v ↦
    Finset.univ.filter fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst = v
  have hcard_inc : ∀ v ∈ V, #(inc v) = dR := fun v hv ↦ by
    have hex := (mem_activeRight_iff hwf).mp (List.mem_toFinset.mp hv)
    have h1 : #(inc v) = g.edges.countP (fun e ↦ e.dst == v) := by
      rw [← card_filter_list_eq_countP]
      exact congrArg Finset.card (by ext i; simp [inc])
    rw [h1, hright v hex]
  have hcard_out : ∀ u ∈ U,
      #(Finset.univ.filter fun idx : Fin g.edges.length ↦ (g.edges[idx]).src = u) = dL :=
    fun u hu ↦ by
      have hex := (mem_activeLeft_iff hwf).mp (List.mem_toFinset.mp hu)
      have h1 : #(Finset.univ.filter fun idx : Fin g.edges.length ↦ (g.edges[idx]).src = u) =
          g.edges.countP (fun e ↦ e.src == u) := by
        rw [← card_filter_list_eq_countP]
        exact congrArg Finset.card (by ext i; simp)
      rw [h1, hleft u hex]
  rw [hyperedgeFinset_eq_sigma, Finset.sum_sigma]
  have hstep1 : ∑ v ∈ V, ∑ t ∈ Fintype.piFinset (fun _ : Fin r ↦ inc v), f (g.edges[t j]).src =
      dR ^ (r - 1) * ∑ v ∈ V, ∑ idx ∈ inc v, f (g.edges[idx]).src := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [sum_piFinset_coord (inc v) j (fun idx ↦ f (g.edges[idx]).src), hcard_inc v hv]
  have hstep2 : ∑ v ∈ V, ∑ idx ∈ inc v, f (g.edges[idx]).src =
      ∑ idx : Fin g.edges.length, f (g.edges[idx]).src :=
    Finset.sum_fiberwise_of_maps_to (g := fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst)
      (fun idx _ ↦ List.mem_toFinset.mpr
        ((mem_activeRight_iff hwf).mpr ⟨g.edges[idx], List.getElem_mem idx.isLt, rfl⟩)) _
  have hstep3 : ∑ idx : Fin g.edges.length, f (g.edges[idx]).src =
      dL * ∑ u ∈ U, f u := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := U)
      (g := fun idx : Fin g.edges.length ↦ (g.edges[idx]).src)
      (fun idx _ ↦ List.mem_toFinset.mpr
        ((mem_activeLeft_iff hwf).mpr ⟨g.edges[idx], List.getElem_mem idx.isLt, rfl⟩))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hconst : ∑ idx ∈ Finset.univ.filter
        (fun idx : Fin g.edges.length ↦ (g.edges[idx]).src = u), f (g.edges[idx]).src =
        ∑ _idx ∈ Finset.univ.filter (fun idx : Fin g.edges.length ↦ (g.edges[idx]).src = u),
          f u :=
      Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, hcard_out u hu]
  rw [hstep1, hstep2, hstep3]
  ring

/-- Card identities for `hyperedgeFinset g r` and `g.edges.length` on a bi-regular graph. -/
private lemma card_hyperedgeFinset_eq {β γ : Type} {g : Cslib.PCP.Encoded.Graph (β → γ)}
    {r dL dR : ℕ} (hr : 1 ≤ r) (hwf : g.WellFormed)
    (hleft : ∀ u, (∃ e ∈ g.edges, e.src = u) → g.edges.countP (fun e ↦ e.src == u) = dL)
    (hright : ∀ v, (∃ e ∈ g.edges, e.dst = v) → g.edges.countP (fun e ↦ e.dst == v) = dR) :
    #(hyperedgeFinset g r) = dL * dR ^ (r - 1) * #(activeLeft g).toFinset ∧
    #(hyperedgeFinset g r) = #(activeRight g).toFinset * dR ^ r ∧
    g.edges.length = #(activeRight g).toFinset * dR := by
  classical
  have h1 : #(hyperedgeFinset g r) = dL * dR ^ (r - 1) * #(activeLeft g).toFinset := by
    have h := sum_hyperedge_src_eq hwf hleft hright (⟨0, by omega⟩ : Fin r) (fun _ ↦ 1)
    simpa using h
  let V := (activeRight g).toFinset
  let inc : ℕ → Finset (Fin g.edges.length) := fun v ↦
    Finset.univ.filter fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst = v
  have hcard_inc : ∀ v ∈ V, #(inc v) = dR := fun v hv ↦ by
    have hex := (mem_activeRight_iff hwf).mp (List.mem_toFinset.mp hv)
    have hc : #(inc v) = g.edges.countP (fun e ↦ e.dst == v) := by
      rw [← card_filter_list_eq_countP]
      exact congrArg Finset.card (by ext i; simp [inc])
    rw [hc, hright v hex]
  have h2 : #(hyperedgeFinset g r) = #V * dR ^ r := by
    rw [hyperedgeFinset_eq_sigma, Finset.card_sigma]
    have hsum : ∑ v ∈ V, #(Fintype.piFinset fun _ : Fin r ↦ inc v) = ∑ _v ∈ V, dR ^ r :=
      Finset.sum_congr rfl fun v hv ↦ by rw [Fintype.card_piFinset]; simp [hcard_inc v hv]
    rw [hsum, Finset.sum_const, smul_eq_mul]
  have h3 : g.edges.length = #V * dR := by
    have hsum : g.edges.length = ∑ idx : Fin g.edges.length, 1 := by simp
    rw [hsum, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := V)
      (g := fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst)
      (fun idx _ ↦ List.mem_toFinset.mpr
        ((mem_activeRight_iff hwf).mpr ⟨g.edges[idx], List.getElem_mem idx.isLt, rfl⟩))]
    have hc : ∑ v ∈ V, ∑ _idx ∈ inc v, 1 = ∑ _v ∈ V, dR :=
      Finset.sum_congr rfl fun v hv ↦ by simp [hcard_inc v hv]
    rw [hc, Finset.sum_const, smul_eq_mul]
  exact ⟨h1, h2, h3⟩

/-- **Heavy-hyperedge bound**: by Markov's inequality and uniform coordinate marginals, the
fraction of `r`-hyperedges hitting any left vertex with `> K` chosen labels is at most `r / K`. -/
private lemma card_heavy_hyperedges_le {ι β : Type*} {r K M : ℕ} (hK : 1 ≤ K)
    (H : Finset ι) (U : Finset ℕ) (src : ι → Fin r → ℕ)
    (hcardH : #H = M * #U)
    (hmarg : ∀ (j : Fin r) (f : ℕ → ℕ), ∑ h ∈ H, f (src h j) = M * ∑ u ∈ U, f u)
    (L : ℕ → Finset β) (hsum_L_le : ∑ u ∈ U, #(L u) ≤ #U) :
    (#(H.filter fun h ↦ ∃ j : Fin r, K < #(L (src h j))) : ℝ) ≤ ((r : ℝ) / K) * #H := by
  have hK_pos : (0 : ℝ) < K := by positivity
  have hmarkov_U : K * #(U.filter fun u ↦ K < #(L u)) ≤ #U := by
    calc K * #(U.filter fun u ↦ K < #(L u))
        = ∑ _u ∈ U.filter (fun u ↦ K < #(L u)), K := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U.filter (fun u ↦ K < #(L u)), #(L u) :=
          Finset.sum_le_sum fun u hu ↦ Nat.le_of_lt (Finset.mem_filter.mp hu).2
      _ ≤ ∑ u ∈ U, #(L u) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ Nat.zero_le _)
      _ ≤ #U := hsum_L_le
  have hper_j : ∀ j : Fin r, #(H.filter fun h ↦ K < #(L (src h j))) =
      M * #(U.filter fun u ↦ K < #(L u)) := fun j ↦ by
    have hm := hmarg j (fun u ↦ if K < #(L u) then 1 else 0)
    simp only [Finset.sum_boole, Nat.cast_id] at hm
    exact hm
  have hcard_le : #(H.filter fun h ↦ ∃ j : Fin r, K < #(L (src h j))) ≤
      ∑ j : Fin r, #(H.filter fun h ↦ K < #(L (src h j))) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    split_ifs with hex
    · rcases hex with ⟨j, hj⟩
      calc 1 = (if K < #(L (src h j)) then 1 else 0) := by simp only [hj, ↓reduceIte]
        _ ≤ ∑ i : Fin r, if K < #(L (src h i)) then 1 else 0 :=
            Finset.single_le_sum (f := fun i : Fin r ↦ if K < #(L (src h i)) then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    · exact Nat.zero_le _
  have hsum_per_j : ∑ j : Fin r, #(H.filter fun h ↦ K < #(L (src h j))) =
      r * (M * #(U.filter fun u ↦ K < #(L u))) := by
    trans ∑ _j : Fin r, (M * #(U.filter fun u ↦ K < #(L u)))
    · exact Finset.sum_congr rfl fun j _ ↦ hper_j j
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hnat_heavy : K * #(H.filter fun h ↦ ∃ j : Fin r, K < #(L (src h j))) ≤ r * #H := by
    calc K * #(H.filter fun h ↦ ∃ j : Fin r, K < #(L (src h j)))
        ≤ K * ∑ j : Fin r, #(H.filter fun h ↦ K < #(L (src h j))) :=
          Nat.mul_le_mul_left K hcard_le
      _ = K * (r * (M * #(U.filter fun u ↦ K < #(L u)))) := by rw [hsum_per_j]
      _ = r * (M * (K * #(U.filter fun u ↦ K < #(L u)))) := by ring
      _ ≤ r * (M * #U) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left M hmarkov_U)
      _ = r * #H := by rw [hcardH]
  have hr_heavy : (K : ℝ) * #(H.filter fun h ↦ ∃ j : Fin r, K < #(L (src h j))) ≤
      (r : ℝ) * #H := by exact_mod_cast hnat_heavy
  rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]
  linarith

/-- Total count of edges hitting each right vertex's most popular projected label is at most
`K * δ * g.edges.length` when every left list has size `≤ K` and the Label Cover value is `≤ δ`. -/
private lemma sum_max_right_cnt_le {β γ : Type} [DecidableEq γ]
    [Nonempty β] {g : Cslib.PCP.Encoded.Graph (β → γ)}
    {K : ℕ} {δ : ℝ} (hwf : g.WellFormed) (hne : g.edges ≠ [])
    (hsound : 1 - (g.toGraph projectionEval).unsatVal ≤ δ)
    (L' : ℕ → Finset β) (hL'_le : ∀ u, #(L' u) ≤ K)
    (ρ : ℕ → γ) :
    (∑ v ∈ (activeRight g).toFinset,
      #((Finset.univ.filter fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst = v).filter
        fun idx ↦ ρ v ∈ (L' (g.edges[idx]).src).image (g.edges[idx]).constraint) : ℝ) ≤
      (K : ℝ) * δ * g.edges.length := by
  let V := (activeRight g).toFinset
  let inc : ℕ → Finset (Fin g.edges.length) := fun v ↦
    Finset.univ.filter fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst = v
  let img : Fin g.edges.length → Finset γ := fun idx ↦
    (L' (g.edges[idx]).src).image (g.edges[idx]).constraint
  obtain ⟨ℓ, hℓ_cover⟩ : ∃ ℓ : Fin K → ℕ → β, ∀ u a, a ∈ L' u → ∃ k : Fin K, ℓ k u = a := by
    let a₀ : β := Classical.arbitrary β
    refine ⟨fun k u ↦ (L' u).toList.getD k.1 a₀, fun u a ha ↦ ?_⟩
    have hmem : a ∈ (L' u).toList := Finset.mem_toList.mpr ha
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    have hlen : (L' u).toList.length = #(L' u) := Finset.length_toList _
    have hltK : idx < K := lt_of_lt_of_le (hlen ▸ hidx_lt) (hL'_le u)
    refine ⟨⟨idx, hltK⟩, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
      hidx_eq]
  have hper_v : ∀ v ∈ V, #((inc v).filter fun idx ↦ ρ v ∈ img idx) ≤
      ∑ k : Fin K, #((inc v).filter fun idx ↦
        (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ v) := fun v _ ↦ by
    have hsub : (inc v).filter (fun idx ↦ ρ v ∈ img idx) ⊆
        Finset.univ.biUnion fun k : Fin K ↦
          (inc v).filter fun idx ↦
            (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ v := fun idx hidx ↦ by
      rcases Finset.mem_filter.mp hidx with ⟨hinc, himg⟩
      rcases Finset.mem_image.mp himg with ⟨a, haL, hca⟩
      obtain ⟨k, hk⟩ := hℓ_cover _ a haL
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hinc, hk.symm ▸ hca⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hswap_step : ∑ v ∈ V, ∑ k : Fin K, #((inc v).filter fun idx ↦
        (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ v) =
      ∑ k : Fin K, #{idx : Fin g.edges.length |
        (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst} := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun idx : Fin g.edges.length ↦
        (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst)
      (t := V) (g := fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst)
      (fun idx _ ↦ List.mem_toFinset.mpr
        ((mem_activeRight_iff hwf).mpr ⟨g.edges[idx], List.getElem_mem idx.isLt, rfl⟩))
      (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card (by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, inc]
      exact ⟨fun ⟨hdst, hsat⟩ ↦ ⟨hdst ▸ hsat, hdst⟩, fun ⟨hsat, hdst⟩ ↦ ⟨hdst, hdst ▸ hsat⟩⟩)
  have hstep : ∑ v ∈ V, #((inc v).filter fun idx ↦ ρ v ∈ img idx) ≤
      ∑ k : Fin K, #{idx : Fin g.edges.length |
        (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst} :=
    (Finset.sum_le_sum hper_v).trans_eq hswap_step
  have hper_k : ∀ k : Fin K,
      (#{idx : Fin g.edges.length |
          (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst} : ℝ) ≤
        δ * g.edges.length := fun k ↦ by
    let σ : ℕ → β × γ := fun x ↦ (ℓ k x, ρ x)
    have hval := (g.toGraph projectionEval).unsatVal_le σ
    have hlen_pos : (0 : ℝ) < g.edges.length :=
      Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
    have hunsat : (g.toGraph projectionEval).unsatFrac σ =
        1 - (#{idx : Fin g.edges.length |
          (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst} : ℝ) /
          g.edges.length := by
      rw [Graph.unsatFrac_toGraph]
      have htot := List.length_eq_countP_add_countP
        (fun d : Edge (β → γ) ↦ projectionEval d.constraint (σ d.src) (σ d.dst)) (l := g.edges)
      have hneg : (fun d : Edge (β → γ) ↦
            decide (¬projectionEval d.constraint (σ d.src) (σ d.dst) = true)) =
          (fun d : Edge (β → γ) ↦ !projectionEval d.constraint (σ d.src) (σ d.dst)) :=
        funext fun _ ↦ by simp
      rw [hneg] at htot
      have hsat_cnt : g.edges.countP (fun d ↦ projectionEval d.constraint (σ d.src) (σ d.dst)) =
          #{idx : Fin g.edges.length |
            (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst} := by
        rw [← card_filter_list_eq_countP]
        exact congrArg Finset.card (by ext idx; simp [projectionEval, σ])
      rw [hsat_cnt] at htot
      have htot_r : (g.edges.length : ℝ) =
          (#{idx : Fin g.edges.length |
            (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst} : ℝ) +
          (g.edges.countP (fun d ↦ !projectionEval d.constraint (σ d.src) (σ d.dst)) : ℝ) := by
        exact_mod_cast htot
      field_simp
      linarith
    have hfrac : (#{idx : Fin g.edges.length |
          (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst} : ℝ) /
          g.edges.length ≤ δ := by linarith
    exact (div_le_iff₀ hlen_pos).mp hfrac
  have hstep_r : (∑ v ∈ V, #((inc v).filter fun idx ↦ ρ v ∈ img idx) : ℝ) ≤
      ∑ k : Fin K, (#{idx : Fin g.edges.length |
        (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst} : ℝ) := by
    exact_mod_cast hstep
  calc (∑ v ∈ V, #((inc v).filter fun idx ↦ ρ v ∈ img idx) : ℝ)
      ≤ ∑ k : Fin K, (#{idx : Fin g.edges.length |
          (g.edges[idx]).constraint (ℓ k (g.edges[idx]).src) = ρ (g.edges[idx]).dst} : ℝ) :=
        hstep_r
    _ ≤ ∑ _k : Fin K, δ * g.edges.length := Finset.sum_le_sum fun k _ ↦ hper_k k
    _ = (K : ℝ) * δ * g.edges.length := by simp [mul_assoc]

/-- **Collision bound via deterministic `Fin K` labelings**. -/
private lemma card_colliding_hyperedges_le {β γ : Type} [Finite γ] [DecidableEq γ]
    [Nonempty β] [Nonempty γ] {g : Cslib.PCP.Encoded.Graph (β → γ)}
    {r K dL dR : ℕ} (hr : 3 ≤ r) {δ : ℝ}
    (hwf : g.WellFormed) (hne : g.edges ≠ [])
    (hleft : ∀ u, (∃ e ∈ g.edges, e.src = u) → g.edges.countP (fun e ↦ e.src == u) = dL)
    (hright : ∀ v, (∃ e ∈ g.edges, e.dst = v) → g.edges.countP (fun e ↦ e.dst == v) = dR)
    (hsound : 1 - (g.toGraph projectionEval).unsatVal ≤ δ)
    (L' : ℕ → Finset β) (hL'_le : ∀ u, #(L' u) ≤ K) :
    (#((hyperedgeFinset g r).filter fun h ↦
        ∃ j₁ j₂ : Fin r, j₁ ≠ j₂ ∧
          (((L' (g.edges[h.2 j₁]).src).image (g.edges[h.2 j₁]).constraint) ∩
           ((L' (g.edges[h.2 j₂]).src).image (g.edges[h.2 j₂]).constraint)).Nonempty) : ℝ) ≤
      (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * δ * #(hyperedgeFinset g r) := by
  have := Fintype.ofFinite γ
  let H := hyperedgeFinset g r
  let V := (activeRight g).toFinset
  let inc : ℕ → Finset (Fin g.edges.length) := fun v ↦
    Finset.univ.filter fun idx : Fin g.edges.length ↦ (g.edges[idx]).dst = v
  let img : Fin g.edges.length → Finset γ := fun idx ↦
    (L' (g.edges[idx]).src).image (g.edges[idx]).constraint
  let cnt : ℕ → γ → ℕ := fun v b ↦ #((inc v).filter fun idx ↦ b ∈ img idx)
  have hcard_inc : ∀ v ∈ V, #(inc v) = dR := fun v hv ↦ by
    have hex := (mem_activeRight_iff hwf).mp (List.mem_toFinset.mp hv)
    have h1 : #(inc v) = g.edges.countP (fun e ↦ e.dst == v) := by
      rw [← card_filter_list_eq_countP]
      exact congrArg Finset.card (by ext i; simp [inc])
    rw [h1, hright v hex]
  obtain ⟨ρ, hρ_max⟩ : ∃ ρ : ℕ → γ, ∀ v b, cnt v b ≤ cnt v (ρ v) := by
    refine ⟨fun v ↦ (Finset.exists_max_image Finset.univ (cnt v) Finset.univ_nonempty).choose,
      fun v b ↦ (Finset.exists_max_image Finset.univ (cnt v) Finset.univ_nonempty).choose_spec.2
        b (Finset.mem_univ b)⟩
  have hsum_M_le : (∑ v ∈ V, cnt v (ρ v) : ℝ) ≤ (K : ℝ) * δ * g.edges.length :=
    sum_max_right_cnt_le hwf hne hsound L' hL'_le ρ
  have hsum_cnt_le : ∀ v ∈ V, ∑ b : γ, cnt v b ≤ dR * K := fun v hv ↦ by
    have hswap : ∑ b : γ, cnt v b = ∑ idx ∈ inc v, #(img idx) := by
      simp only [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [← Finset.card_filter]
      exact congrArg Finset.card (by ext b; simp)
    rw [hswap]
    calc ∑ idx ∈ inc v, #(img idx)
        ≤ ∑ _idx ∈ inc v, K :=
          Finset.sum_le_sum fun idx _ ↦ Finset.card_image_le.trans (hL'_le _)
      _ = dR * K := by rw [Finset.sum_const, smul_eq_mul, hcard_inc v hv]
  have hpair_v : ∀ v ∈ V,
      #((inc v ×ˢ inc v).filter fun p ↦ (img p.1 ∩ img p.2).Nonempty) ≤
        cnt v (ρ v) * (dR * K) := fun v hv ↦ by
    have hle1 : #((inc v ×ˢ inc v).filter fun p ↦ (img p.1 ∩ img p.2).Nonempty) ≤
        ∑ b : γ, cnt v b * cnt v b := by
      have hsub : ((inc v ×ˢ inc v).filter fun p ↦ (img p.1 ∩ img p.2).Nonempty) ⊆
          Finset.univ.biUnion fun b : γ ↦
            ((inc v).filter fun idx ↦ b ∈ img idx) ×ˢ
            ((inc v).filter fun idx ↦ b ∈ img idx) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpinc, b, hb⟩
        rcases Finset.mem_inter.mp hb with ⟨hb1, hb2⟩
        rcases Finset.mem_product.mp hpinc with ⟨h1, h2⟩
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨h1, hb1⟩, Finset.mem_filter.mpr ⟨h2, hb2⟩⟩⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [Finset.card_product]
    calc _ ≤ ∑ b : γ, cnt v b * cnt v b := hle1
      _ ≤ ∑ b : γ, cnt v (ρ v) * cnt v b :=
          Finset.sum_le_sum fun b _ ↦ Nat.mul_le_mul_right _ (hρ_max v b)
      _ = cnt v (ρ v) * ∑ b : γ, cnt v b := (Finset.mul_sum _ _ _).symm
      _ ≤ cnt v (ρ v) * (dR * K) := Nat.mul_le_mul_left _ (hsum_cnt_le v hv)
  let pairs := (Finset.univ : Finset (Fin r × Fin r)).filter fun q ↦ q.1 ≠ q.2
  have hcard_union : #(H.filter fun h ↦
      ∃ j₁ j₂ : Fin r, j₁ ≠ j₂ ∧ (img (h.2 j₁) ∩ img (h.2 j₂)).Nonempty) ≤
      ∑ q ∈ pairs, #(H.filter fun h ↦ (img (h.2 q.1) ∩ img (h.2 q.2)).Nonempty) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    split_ifs with hex
    · rcases hex with ⟨j₁, j₂, hne, hb⟩
      have hq : (j₁, j₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      calc 1 = (if (img (h.2 (j₁, j₂).1) ∩ img (h.2 (j₁, j₂).2)).Nonempty then 1 else 0) :=
            by simp only [hb, ↓reduceIte]
        _ ≤ ∑ q ∈ pairs,
              if (img (h.2 q.1) ∩ img (h.2 q.2)).Nonempty then 1 else 0 :=
            Finset.single_le_sum
              (f := fun q : Fin r × Fin r ↦
                if (img (h.2 q.1) ∩ img (h.2 q.2)).Nonempty then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) hq
    · exact Nat.zero_le _
  have hper_pair : ∀ q ∈ pairs,
      #(H.filter fun h ↦ (img (h.2 q.1) ∩ img (h.2 q.2)).Nonempty) ≤
        dR ^ (r - 2) * (dR * K) * ∑ v ∈ V, cnt v (ρ v) := fun q hq ↦ by
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    have hsig : #(H.filter fun h ↦ (img (h.2 q.1) ∩ img (h.2 q.2)).Nonempty) =
        ∑ v ∈ V, #((Fintype.piFinset (fun _ : Fin r ↦ inc v)).filter fun t ↦
          (img (t q.1) ∩ img (t q.2)).Nonempty) := by
      dsimp only [H]
      rw [hyperedgeFinset_eq_sigma, Finset.filter_sigma, Finset.card_sigma]
    rw [hsig]
    calc ∑ v ∈ V, #((Fintype.piFinset (fun _ : Fin r ↦ inc v)).filter fun t ↦
            (img (t q.1) ∩ img (t q.2)).Nonempty)
        = ∑ v ∈ V, dR ^ (r - 2) *
            #((inc v ×ˢ inc v).filter fun p ↦ (img p.1 ∩ img p.2).Nonempty) :=
          Finset.sum_congr rfl fun v hv ↦ by
            rw [card_piFinset_pair_filter (inc v) hne
              (fun e₁ e₂ ↦ (img e₁ ∩ img e₂).Nonempty), hcard_inc v hv]
      _ ≤ ∑ v ∈ V, dR ^ (r - 2) * (cnt v (ρ v) * (dR * K)) :=
          Finset.sum_le_sum fun v hv ↦ Nat.mul_le_mul_left _ (hpair_v v hv)
      _ = dR ^ (r - 2) * (dR * K) * ∑ v ∈ V, cnt v (ρ v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hpairs_card : #pairs ≤ r ^ 2 := by
    calc #pairs ≤ #(Finset.univ : Finset (Fin r × Fin r)) := Finset.card_filter_le _ _
      _ = r ^ 2 := by simp [sq]
  have hnat : #(H.filter fun h ↦
        ∃ j₁ j₂ : Fin r, j₁ ≠ j₂ ∧ (img (h.2 j₁) ∩ img (h.2 j₂)).Nonempty) ≤
      r ^ 2 * (dR ^ (r - 2) * (dR * K) * ∑ v ∈ V, cnt v (ρ v)) := by
    calc _ ≤ ∑ q ∈ pairs,
              #(H.filter fun h ↦ (img (h.2 q.1) ∩ img (h.2 q.2)).Nonempty) := hcard_union
      _ ≤ ∑ _q ∈ pairs, (dR ^ (r - 2) * (dR * K) * ∑ v ∈ V, cnt v (ρ v)) :=
            Finset.sum_le_sum hper_pair
      _ = #pairs * (dR ^ (r - 2) * (dR * K) * ∑ v ∈ V, cnt v (ρ v)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ r ^ 2 * (dR ^ (r - 2) * (dR * K) * ∑ v ∈ V, cnt v (ρ v)) :=
            Nat.mul_le_mul_right _ hpairs_card
  obtain ⟨_, hH_V, hE_V⟩ := card_hyperedgeFinset_eq (by omega : 1 ≤ r) hwf hleft hright
  have hdR_pow : (dR : ℝ) ^ (r - 2) * dR * dR = (dR : ℝ) ^ r := by
    have : r - 2 + 1 + 1 = r := by omega
    rw [← pow_succ, ← pow_succ, this]
  calc (#(H.filter fun h ↦
          ∃ j₁ j₂ : Fin r, j₁ ≠ j₂ ∧ (img (h.2 j₁) ∩ img (h.2 j₂)).Nonempty) : ℝ)
      ≤ ((r ^ 2 * (dR ^ (r - 2) * (dR * K) * ∑ v ∈ V, cnt v (ρ v)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
    _ = (r : ℝ) ^ 2 * ((dR : ℝ) ^ (r - 2) * ((dR : ℝ) * K) * (∑ v ∈ V, cnt v (ρ v) : ℝ)) := by
        push_cast; ring
    _ ≤ (r : ℝ) ^ 2 * ((dR : ℝ) ^ (r - 2) * ((dR : ℝ) * K) * ((K : ℝ) * δ * g.edges.length)) := by
        gcongr
    _ = (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * δ * ((#V : ℝ) * ((dR : ℝ) ^ (r - 2) * dR * dR)) := by
        rw [hE_V]; push_cast; ring
    _ = (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * δ * #(hyperedgeFinset g r) := by
        rw [hdR_pow, hH_V]; push_cast; ring

/-- **Clean hypergrid coverage lemma**: if `B : Fin r → Finset γ` are pairwise disjoint, then the
fraction of grid points `x : γ → Fin r` satisfying `∃ j, ∃ b ∈ B j, x b = j` is
`1 - (1 - 1 / r) ^ (∑ j, #(B j))`. -/
private lemma card_clean_grid_covered {γ : Type*} [Fintype γ] [DecidableEq γ]
    {r : ℕ} (hr : 1 ≤ r) (B : Fin r → Finset γ)
    (hdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) :
    (#(Finset.univ.filter fun x : γ → Fin r ↦ ∃ j : Fin r, ∃ b ∈ B j, x b = j) : ℝ) /
        (Fintype.card (γ → Fin r) : ℝ) =
      1 - (1 - 1 / (r : ℝ)) ^ (∑ j : Fin r, #(B j)) := by
  classical
  let U : Finset γ := Finset.univ.biUnion B
  have hU_card : #U = ∑ j : Fin r, #(B j) :=
    Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hdisj j₁ j₂ hne
  let uncov := Finset.univ.filter fun x : γ → Fin r ↦ ∀ j : Fin r, ∀ b ∈ B j, x b ≠ j
  have huncov_eq : uncov =
      Fintype.piFinset fun b : γ ↦ Finset.univ.filter fun j : Fin r ↦ b ∉ B j := by
    ext x
    simp only [uncov, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h b hb ↦ h (x b) b hb rfl, fun h j b hb hxj ↦ h b (hxj ▸ hb)⟩
  have hfiber_card : ∀ b : γ,
      #(Finset.univ.filter fun j : Fin r ↦ b ∉ B j) = if b ∈ U then r - 1 else r := fun b ↦ by
    by_cases hb : b ∈ U
    · simp only [hb, ↓reduceIte]
      rcases Finset.mem_biUnion.mp hb with ⟨j₀, _, hbj₀⟩
      have heq : (Finset.univ.filter fun j : Fin r ↦ b ∉ B j) = Finset.univ.erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro hnot hjj; exact hnot (hjj ▸ hbj₀)
        · intro hne hbj
          exact Finset.disjoint_left.mp (hdisj j j₀ hne) hbj hbj₀
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    · simp only [hb, ↓reduceIte]
      have heq : (Finset.univ.filter fun j : Fin r ↦ b ∉ B j) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro hbj
        exact hb (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hbj⟩)
      rw [heq, Finset.card_fin]
  have huncov_card : (#uncov : ℝ) / (Fintype.card (γ → Fin r) : ℝ) =
      (1 - 1 / (r : ℝ)) ^ #U := by
    have hr_pos : (0 : ℝ) < r := by positivity
    rw [huncov_eq, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
    have hprod_eq : (∏ b : γ, (#(Finset.univ.filter fun j : Fin r ↦ b ∉ B j) : ℝ)) /
        (∏ _b : γ, (r : ℝ)) =
        ∏ b : γ, (if b ∈ U then (1 - 1 / (r : ℝ)) else 1) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [hfiber_card b]
      split_ifs
      · rw [Nat.cast_sub hr, Nat.cast_one]
        field_simp
      · exact div_self hr_pos.ne'
    have hden_eq : (∏ _b : γ, (r : ℝ)) = ((r ^ Fintype.card γ : ℕ) : ℝ) := by simp
    rw [← hden_eq]
    push_cast
    rw [hprod_eq, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : Finset.univ.filter (fun b : γ ↦ b ∈ U) = U := by ext b; simp
    rw [hfilt]
  have hsplit : #(Finset.univ.filter fun x : γ → Fin r ↦ ∃ j : Fin r, ∃ b ∈ B j, x b = j) +
      #uncov = Fintype.card (γ → Fin r) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (γ → Fin r)))
      (fun x ↦ ∃ j : Fin r, ∃ b ∈ B j, x b = j)
    have hnot : (Finset.univ.filter fun x : γ → Fin r ↦ ¬∃ j : Fin r, ∃ b ∈ B j, x b = j) =
        uncov := by
      ext x
      simp only [uncov, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    rw [hnot, Finset.card_univ] at h
    exact h
  have htot_pos : (0 : ℝ) < Fintype.card (γ → Fin r) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast pow_pos (by omega : 0 < r) (Fintype.card γ)
  have hsplit_r :
      (#(Finset.univ.filter fun x : γ → Fin r ↦ ∃ j : Fin r, ∃ b ∈ B j, x b = j) : ℝ) +
        (#uncov : ℝ) = (Fintype.card (γ → Fin r) : ℝ) := by
    exact_mod_cast hsplit
  rw [← hU_card, ← huncov_card]
  field_simp
  linarith

/-! ### Soundness of Feige's reduction -/

/-- Average hypergrid coverage bound for any label assignment `L : ℕ → Finset β` with average size
at most `1` on `activeLeft g`. -/
private lemma avg_hypergrid_cov_le {β γ : Type} [Fintype γ] [DecidableEq γ]
    [Nonempty β] [Nonempty γ] {g : Cslib.PCP.Encoded.Graph (β → γ)}
    {r K : ℕ} (hr : 3 ≤ r) (hK : 1 ≤ K) {δ : ℝ}
    (hbi : IsBiRegularLabelCover g)
    (hsound : 1 - (g.toGraph projectionEval).unsatVal ≤ δ)
    (L : ℕ → Finset β)
    (hsum_L_le : ∑ u ∈ (activeLeft g).toFinset, #(L u) ≤ #(activeLeft g).toFinset) :
    (∑ h ∈ hyperedgeFinset g r,
        (#(Finset.univ.filter fun x : γ → Fin r ↦
          ∃ b : γ, b ∈ (L (g.edges[h.2 (x b)]).src).image (g.edges[h.2 (x b)]).constraint) : ℝ) /
        (Fintype.card (γ → Fin r) : ℝ)) / (#(hyperedgeFinset g r) : ℝ) ≤
      (1 - Real.exp (-1) + 1 / ((r : ℝ) - 1)) + (r : ℝ) / K +
        (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * δ := by
  obtain ⟨dL, dR, hdL, hdR, hleft, hright⟩ := hbi.exists_degrees
  let H := hyperedgeFinset g r
  let U := (activeLeft g).toFinset
  let M : ℕ := Fintype.card (γ → Fin r)
  have hM_pos : (0 : ℝ) < M := by
    have : 0 < M := by
      dsimp only [M]; rw [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos (by omega) _
    exact Nat.cast_pos.mpr this
  obtain ⟨hH_U, _, _⟩ := card_hyperedgeFinset_eq (by omega : 1 ≤ r) hbi.wellFormed hleft hright
  have hH_U' : #H = dL * dR ^ (r - 1) * #U := hH_U
  have hU_pos : 0 < #U := by
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil g.edges hbi.edges_nonempty
    exact Finset.card_pos.mpr ⟨e₀.src, List.mem_toFinset.mpr
      ((mem_activeLeft_iff hbi.wellFormed).mpr ⟨e₀, he₀, rfl⟩)⟩
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by
    rw [hH_U']; exact Nat.mul_pos (Nat.mul_pos hdL (Nat.pow_pos hdR)) hU_pos)
  have hH_pos : (0 : ℝ) < #H := Nat.cast_pos.mpr hH_ne.card_pos
  let B_of : (Σ _v : ℕ, Fin r → Fin g.edges.length) → Fin r → Finset γ := fun h j ↦
    (L (g.edges[h.2 j]).src).image (g.edges[h.2 j]).constraint
  let covCount : (Σ _v : ℕ, Fin r → Fin g.edges.length) → ℕ := fun h ↦
    #(Finset.univ.filter fun x : γ → Fin r ↦ ∃ b : γ, b ∈ B_of h (x b))
  let L' : ℕ → Finset β := fun u ↦ if #(L u) ≤ K then L u else ∅
  have hL'_le : ∀ u, #(L' u) ≤ K := fun u ↦ by
    dsimp only [L']; split_ifs with h; exacts [h, Nat.zero_le _]
  let H_heavy := H.filter fun h ↦ ∃ j : Fin r, K < #(L (g.edges[h.2 j]).src)
  let H_coll := H.filter fun h ↦
    ∃ j₁ j₂ : Fin r, j₁ ≠ j₂ ∧
      (((L' (g.edges[h.2 j₁]).src).image (g.edges[h.2 j₁]).constraint) ∩
       ((L' (g.edges[h.2 j₂]).src).image (g.edges[h.2 j₂]).constraint)).Nonempty
  let s_h : (Σ _v : ℕ, Fin r → Fin g.edges.length) → ℕ := fun h ↦
    ∑ j : Fin r, #(L (g.edges[h.2 j]).src)
  let q : ℝ := 1 - 1 / (r : ℝ)
  have hq0 : 0 < q := by
    have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
    have hr_pos : (0 : ℝ) < r := by positivity
    dsimp only [q]
    rw [sub_pos, div_lt_one hr_pos]
    linarith
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hpoint : ∀ h ∈ H,
      (covCount h : ℝ) / M ≤
        (1 - q ^ (s_h h)) + (if h ∈ H_heavy then (1 : ℝ) else 0) +
          (if h ∈ H_coll then (1 : ℝ) else 0) := fun h hh ↦ by
    have hcov_le1 : (covCount h : ℝ) / M ≤ 1 := by
      have hc : covCount h ≤ M := Finset.card_le_univ _
      exact (div_le_one hM_pos).mpr (Nat.cast_le.mpr hc)
    have hpow_le1 : q ^ (s_h h) ≤ 1 := pow_le_one₀ hq0.le hq1
    by_cases hhv : h ∈ H_heavy
    · simp only [hhv, ↓reduceIte]
      split_ifs <;> linarith
    · by_cases hco : h ∈ H_coll
      · simp only [hhv, hco, ↓reduceIte]
        linarith
      · simp only [hhv, hco, ↓reduceIte, add_zero]
        have hlight : ∀ j : Fin r, #(L (g.edges[h.2 j]).src) ≤ K := fun j ↦ by
          by_contra hgt
          exact hhv (Finset.mem_filter.mpr ⟨hh, j, Nat.lt_of_not_le hgt⟩)
        have hdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (B_of h j₁) (B_of h j₂) :=
          fun j₁ j₂ hne ↦ by
            rw [Finset.disjoint_left]
            intro b hb1 hb2
            rcases Finset.mem_image.mp hb1 with ⟨a₁, ha₁, hc₁⟩
            rcases Finset.mem_image.mp hb2 with ⟨a₂, ha₂, hc₂⟩
            have h1' : a₁ ∈ L' (g.edges[h.2 j₁]).src := by
              dsimp only [L']; split_ifs with hle; exacts [ha₁, absurd (hlight j₁) hle]
            have h2' : a₂ ∈ L' (g.edges[h.2 j₂]).src := by
              dsimp only [L']; split_ifs with hle; exacts [ha₂, absurd (hlight j₂) hle]
            exact hco (Finset.mem_filter.mpr ⟨hh, j₁, j₂, hne,
              ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a₁, h1', hc₁⟩,
                Finset.mem_image.mpr ⟨a₂, h2', hc₂⟩⟩⟩⟩)
        have hcov_eq : covCount h =
            #(Finset.univ.filter fun x : γ → Fin r ↦ ∃ j : Fin r, ∃ b ∈ B_of h j, x b = j) := by
          dsimp only [covCount]
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨b, hb⟩ ↦ ⟨x b, b, hb, rfl⟩, fun ⟨j, b, hb, hxj⟩ ↦ ⟨b, hxj.symm ▸ hb⟩⟩
        rw [hcov_eq, card_clean_grid_covered (by omega : 1 ≤ r) (B_of h) hdisj]
        have hsum_B : ∑ j : Fin r, #(B_of h j) ≤ s_h h :=
          Finset.sum_le_sum fun j _ ↦ Finset.card_image_le
        have hpow_anti : q ^ (s_h h) ≤ q ^ (∑ j : Fin r, #(B_of h j)) :=
          pow_le_pow_of_le_one hq0.le hq1 hsum_B
        linarith
  have hheavy_le : (#H_heavy : ℝ) ≤ ((r : ℝ) / K) * #H :=
    card_heavy_hyperedges_le hK H U (fun h j ↦ (g.edges[h.2 j]).src) hH_U'
      (fun j f ↦ sum_hyperedge_src_eq hbi.wellFormed hleft hright j f) L hsum_L_le
  have hcoll_le : (#H_coll : ℝ) ≤ (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * δ * #H :=
    card_colliding_hyperedges_le hr hbi.wellFormed hbi.edges_nonempty hleft hright hsound
      L' hL'_le
  have havg_s : (∑ h ∈ H, (s_h h : ℝ)) / (#H : ℝ) ≤ r := by
    have hnat_s : ∑ h ∈ H, s_h h ≤ r * #H := by
      have hswap : ∑ h ∈ H, s_h h = ∑ j : Fin r, ∑ h ∈ H, #(L (g.edges[h.2 j]).src) :=
        Finset.sum_comm
      rw [hswap]
      have hper_j : ∀ j : Fin r, ∑ h ∈ H, #(L (g.edges[h.2 j]).src) =
          dL * dR ^ (r - 1) * ∑ u ∈ U, #(L u) := fun j ↦
        sum_hyperedge_src_eq hbi.wellFormed hleft hright j (fun u ↦ #(L u))
      have hsum_eq : ∑ j : Fin r, ∑ h ∈ H, #(L (g.edges[h.2 j]).src) =
          r * (dL * dR ^ (r - 1) * ∑ u ∈ U, #(L u)) := by
        calc ∑ j : Fin r, ∑ h ∈ H, #(L (g.edges[h.2 j]).src)
            = ∑ _j : Fin r, (dL * dR ^ (r - 1) * ∑ u ∈ U, #(L u)) :=
              Finset.sum_congr rfl fun j _ ↦ hper_j j
          _ = r * (dL * dR ^ (r - 1) * ∑ u ∈ U, #(L u)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hsum_eq, hH_U']
      exact Nat.mul_le_mul_left r (Nat.mul_le_mul_left _ hsum_L_le)
    rw [div_le_iff₀ hH_pos]
    exact_mod_cast hnat_s
  have hjensen : q ^ r ≤ (∑ h ∈ H, q ^ (s_h h)) / (#H : ℝ) := by
    have h1 := rpow_avg_le_avg_pow H hH_ne hq0 s_h
    have h2 : q ^ (r : ℝ) ≤ q ^ ((∑ h ∈ H, (s_h h : ℝ)) / (#H : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1 havg_s
    rw [Real.rpow_natCast] at h2
    exact h2.trans h1
  have hexp := exp_neg_one_sub_le_one_sub_inv_pow hr
  have htot_sum : (∑ h ∈ H, (covCount h : ℝ) / M) ≤
      (#H : ℝ) - (∑ h ∈ H, q ^ (s_h h)) + (#H_heavy : ℝ) + (#H_coll : ℝ) := by
    calc ∑ h ∈ H, (covCount h : ℝ) / M
        ≤ ∑ h ∈ H, ((1 - q ^ (s_h h)) + (if h ∈ H_heavy then (1 : ℝ) else 0) +
            (if h ∈ H_coll then (1 : ℝ) else 0)) := Finset.sum_le_sum hpoint
      _ = (∑ _h ∈ H, (1 : ℝ)) - (∑ h ∈ H, q ^ (s_h h)) +
          (∑ h ∈ H, if h ∈ H_heavy then (1 : ℝ) else 0) +
          (∑ h ∈ H, if h ∈ H_coll then (1 : ℝ) else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (#H : ℝ) - (∑ h ∈ H, q ^ (s_h h)) + (#H_heavy : ℝ) + (#H_coll : ℝ) := by
          have h1 : (∑ h ∈ H, if h ∈ H_heavy then (1 : ℝ) else 0) = (#H_heavy : ℝ) := by
            rw [Finset.sum_boole]
            exact congrArg (fun n : ℕ ↦ (n : ℝ))
              (congrArg Finset.card (by ext h; simp [H_heavy]))
          have h2 : (∑ h ∈ H, if h ∈ H_coll then (1 : ℝ) else 0) = (#H_coll : ℝ) := by
            rw [Finset.sum_boole]
            exact congrArg (fun n : ℕ ↦ (n : ℝ))
              (congrArg Finset.card (by ext h; simp [H_coll]))
          simp [h1, h2]
  have hfinal_div : (∑ h ∈ H, (covCount h : ℝ) / M) / (#H : ℝ) ≤
      1 - (∑ h ∈ H, q ^ (s_h h)) / (#H : ℝ) + (#H_heavy : ℝ) / (#H : ℝ) +
        (#H_coll : ℝ) / (#H : ℝ) := by
    have h := div_le_div_of_nonneg_right htot_sum hH_pos.le
    have hsplit_div : ((#H : ℝ) - (∑ h ∈ H, q ^ (s_h h)) + (#H_heavy : ℝ) + (#H_coll : ℝ)) /
        (#H : ℝ) = 1 - (∑ h ∈ H, q ^ (s_h h)) / (#H : ℝ) + (#H_heavy : ℝ) / (#H : ℝ) +
          (#H_coll : ℝ) / (#H : ℝ) := by
      field_simp
    linarith
  have hheavy_div : (#H_heavy : ℝ) / (#H : ℝ) ≤ (r : ℝ) / K :=
    (div_le_iff₀ hH_pos).mpr hheavy_le
  have hcoll_div : (#H_coll : ℝ) / (#H : ℝ) ≤ (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * δ :=
    (div_le_iff₀ hH_pos).mpr hcoll_le
  change (∑ h ∈ H, (covCount h : ℝ) / M) / (#H : ℝ) ≤ _
  linarith

private lemma feigeReduction_sound {β γ : Type} [Finite γ] [DecidableEq γ]
    [Nonempty β] [Nonempty γ]
    {r K : ℕ} (hr : 3 ≤ r) (hK : 1 ≤ K) {δ : ℝ} (fallback : γ)
    {bs : List β} (hbs_all : ∀ a, a ∈ bs)
    {xs : List (γ → Fin r)} (hxs_nodup : xs.Nodup) (hxs_all : ∀ x, x ∈ xs)
    {g : Cslib.PCP.Encoded.Graph (β → γ)} (hbi : IsBiRegularLabelCover g)
    (hsound : 1 - (g.toGraph projectionEval).unsatVal ≤ δ) :
    (setSystemOptCoverage (feigeReduction r fallback bs xs g).1
        (feigeReduction r fallback bs xs g).2 : ℝ) /
        #(feigeReduction r fallback bs xs g).1.ground.toFinset ≤
      (1 - Real.exp (-1) + 1 / ((r : ℝ) - 1)) + (r : ℝ) / K +
        (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * δ := by
  have := Fintype.ofFinite γ
  classical
  let S := (feigeReduction r fallback bs xs g).1
  let b := (feigeReduction r fallback bs xs g).2
  let H := hyperedgeFinset g r
  let U := (activeLeft g).toFinset
  let M : ℕ := Fintype.card (γ → Fin r)
  have hground_card : #S.ground.toFinset = #H * M :=
    card_feigeGround_eq fallback hxs_nodup hxs_all g
  obtain ⟨C, hC_le, hC_eq⟩ := exists_card_setSystemCovered_eq_opt S b
  have hbs_pos : 0 < bs.length := List.length_pos_of_mem (hbs_all (Classical.arbitrary β))
  have hsets_len : S.sets.length = (activeLeft g).length * bs.length :=
    length_feigeReduction_sets r fallback bs xs g
  let decodeIdx : Fin S.sets.length → ℕ × β := fun i ↦
    have hu : i.1 / bs.length < (activeLeft g).length := by
      have hi : i.1 < bs.length * (activeLeft g).length := by
        rw [mul_comm, ← hsets_len]; exact i.isLt
      exact Nat.div_lt_of_lt_mul hi
    have ha : i.1 % bs.length < bs.length := Nat.mod_lt _ hbs_pos
    ((activeLeft g)[i.1 / bs.length]'hu, bs[i.1 % bs.length]'ha)
  have hdecode_set : ∀ i : Fin S.sets.length,
      S.sets[i] = feigeSetFor r fallback xs g (decodeIdx i).1 (decodeIdx i).2 := fun i ↦ by
    obtain ⟨hu, ha, heq⟩ := getElem_flatMap_map (activeLeft g) bs
      (fun u a ↦ feigeSetFor r fallback xs g u a) hbs_pos i.1 i.isLt
    exact heq
  let C_pairs : Finset (ℕ × β) := C.image decodeIdx
  let L : ℕ → Finset β := fun u ↦ (C_pairs.filter fun p ↦ p.1 = u).image Prod.snd
  have hsum_L_le : ∑ u ∈ U, #(L u) ≤ #U := by
    have hsum_eq : ∑ u ∈ U, #(L u) = #C_pairs := by
      have hcard_L : ∀ u ∈ U, #(L u) = #(C_pairs.filter fun p ↦ p.1 = u) := fun u _ ↦
        Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ (h : p₁.2 = p₂.2) ↦
          Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
      rw [Finset.sum_congr rfl hcard_L]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := C_pairs) (t := U) (g := Prod.fst)
        (fun p hp ↦ by
          rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
          exact List.mem_toFinset.mpr (List.getElem_mem _))
        (fun _ ↦ (1 : ℕ))
      simpa using hfib
    calc ∑ u ∈ U, #(L u) = #C_pairs := hsum_eq
      _ ≤ #C := Finset.card_image_le
      _ ≤ b := hC_le
      _ = #U := (List.toFinset_card_of_nodup (nodup_activeLeft g)).symm
  let covCount : (Σ _v : ℕ, Fin r → Fin g.edges.length) → ℕ := fun h ↦
    #(Finset.univ.filter fun x : γ → Fin r ↦
      ∃ b : γ, b ∈ (L (g.edges[h.2 (x b)]).src).image (g.edges[h.2 (x b)]).constraint)
  have hcov_le_sum : #(setSystemCovered S C) ≤ ∑ h ∈ H, covCount h := by
    let Target := H.sigma fun h ↦ (Finset.univ : Finset (Fin xs.length)).filter fun xi ↦
      ∃ b : γ, b ∈ (L (g.edges[h.2 ((xs[xi]) b)]).src).image (g.edges[h.2 ((xs[xi]) b)]).constraint
    have hcard_T : #Target = ∑ h ∈ H, covCount h := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp only [covCount]
      refine Finset.card_bij (fun xi _ ↦ xs[xi]) (fun xi hxi ↦ ?_) (fun i₁ _ i₂ _ heq ↦ ?_)
        (fun x hx ↦ ?_)
      · rcases Finset.mem_filter.mp hxi with ⟨_, hcov⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hxs_nodup).mp heq)
      · rcases Finset.mem_filter.mp hx with ⟨_, hcov⟩
        obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp (hxs_all x)
        exact ⟨⟨idx, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hcov⟩, heq⟩
    rw [← hcard_T]
    let groundMap : (Σ _h : Σ _v : ℕ, Fin r → Fin g.edges.length, Fin xs.length) → ℕ := fun q ↦
      Nat.pair (Nat.pair q.1.1 (encodeTupleFixed r (List.ofFn fun j ↦ (q.1.2 j).1))) q.2.1
    have hsub : setSystemCovered S C ⊆ Target.image groundMap := by
      intro z hz
      rcases mem_setSystemCovered_iff.mp hz with ⟨hz_ground, i, hiC, hz_set⟩
      rcases (mem_feigeReduction_ground_iff fallback).mp hz_ground with
        ⟨v, hv, ts, hts, xi, hxilt, rfl⟩
      obtain ⟨t, ht, hofFn⟩ := exists_ofFn_of_mem_tupleLists fallback hts
      let h : Σ _v : ℕ, Fin r → Fin g.edges.length := ⟨v, t⟩
      have hhH : h ∈ H := mem_hyperedgeFinset_iff.mpr ⟨hv, ht⟩
      have hground_eq : groundMap ⟨h, ⟨xi, hxilt⟩⟩ =
          Nat.pair (Nat.pair v (encodeTupleFixed r ts)) xi := by
        dsimp only [groundMap, h]
        rw [hofFn]
      rw [hdecode_set i, ← hofFn] at hz_set
      obtain ⟨j, hsrc, hxj⟩ := (mem_feigeSetFor_iff fallback hhH hxilt
        (decodeIdx i).1 (decodeIdx i).2).mp hz_set
      have haL : (decodeIdx i).2 ∈ L (g.edges[h.2 j]).src := by
        refine Finset.mem_image.mpr ⟨decodeIdx i, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i, hiC, rfl⟩, hsrc.symm⟩, rfl⟩
      let xiFin : Fin xs.length := ⟨xi, hxilt⟩
      let b₀ : γ := (g.edges[h.2 j]).constraint (decodeIdx i).2
      have hb₀ : b₀ ∈ (L (g.edges[h.2 ((xs[xiFin]) b₀)]).src).image
          (g.edges[h.2 ((xs[xiFin]) b₀)]).constraint := by
        have hx0 : (xs[xiFin]) b₀ = j := hxj
        have hmem : b₀ ∈ (L (g.edges[h.2 j]).src).image (g.edges[h.2 j]).constraint :=
          Finset.mem_image.mpr ⟨(decodeIdx i).2, haL, rfl⟩
        have hgoal : ∀ j' : Fin r, j' = j →
            b₀ ∈ (L (g.edges[h.2 j']).src).image (g.edges[h.2 j']).constraint :=
          fun j' hj' ↦ hj' ▸ hmem
        exact hgoal _ hx0
      exact Finset.mem_image.mpr ⟨⟨h, xiFin⟩, Finset.mem_sigma.mpr ⟨hhH,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₀, hb₀⟩⟩, hground_eq⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hmain_div : (setSystemOptCoverage S b : ℝ) / (#S.ground.toFinset : ℝ) ≤
      (∑ h ∈ H, (covCount h : ℝ) / M) / (#H : ℝ) := by
    rw [← hC_eq, hground_card, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (M : ℝ)]
    have hcov_r : (#(setSystemCovered S C) : ℝ) ≤ ∑ h ∈ H, (covCount h : ℝ) := by
      exact_mod_cast hcov_le_sum
    exact div_le_div_of_nonneg_right hcov_r (by positivity)
  have halg := avg_hypergrid_cov_le hr hK hbi hsound L hsum_L_le
  exact hmain_div.trans halg

/-- Polymorphic gap-preserving reduction from bi-regular Label Cover to normalized Gap Maximum
Coverage. -/
private theorem polyTimeReducible_GapBiRegularLabelCover_GapMaxCoverage
    {β γ : Type} [Finite β] [Finite γ] [DecidableEq γ]
    [Nonempty β] [Nonempty γ] (encC : (β → γ) ↪ List Bool)
    {r K : ℕ} (hr : 3 ≤ r) (hK : 1 ≤ K) {δ ε : ℝ}
    (hsum : 1 / ((r : ℝ) - 1) + (r : ℝ) / K + (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * δ ≤ ε)
    (hgap : 1 - Real.exp (-1) + ε < 1) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encC) encSetCover
      (GapBiRegularLabelCover β γ 1 δ)
      (GapMaxCoverage 1 (1 - Real.exp (-1) + ε)) := by
  have := Fintype.ofFinite β
  have := Fintype.ofFinite γ
  classical
  let fallback : γ := Classical.arbitrary γ
  let bs : List β := (Finset.univ : Finset β).toList
  let xs : List (γ → Fin r) := (Finset.univ : Finset (γ → Fin r)).toList
  have hbs_all : ∀ a : β, a ∈ bs := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  have hxs_nodup : xs.Nodup := Finset.nodup_toList _
  have hxs_all : ∀ x : γ → Fin r, x ∈ xs := fun x ↦ Finset.mem_toList.mpr (Finset.mem_univ x)
  refine ⟨feigeReduction r fallback bs xs,
    isPolyTime_feigeReduction encC r fallback bs xs, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · rw [mem_yes_GapBiRegularLabelCover] at hg
    rcases hg with ⟨hyes, hbi⟩
    have hnorm := isNorm_feigeReduction (by omega : 1 ≤ r) fallback hbs_all hxs_all hbi
    have hsat : (g.toGraph projectionEval).Satisfiable := by
      have h0 := (g.toGraph projectionEval).unsatVal_nonneg
      exact (ConstraintGraph.unsatVal_eq_zero_iff _).mp (by linarith)
    have hopt := feigeReduction_complete (r := r) (xs := xs) fallback hbs_all hbi hsat
    have hpos : (0 : ℝ) < #(feigeReduction r fallback bs xs g).1.ground.toFinset := by
      have hlen : 0 < (feigeReduction r fallback bs xs g).1.ground.length :=
        List.length_pos_iff.mpr hnorm.ground_nonempty
      rw [List.toFinset_card_of_nodup hnorm.ground_nodup]
      exact Nat.cast_pos.mpr hlen
    rw [mem_yes_GapMaxCoverage, hopt, div_self hpos.ne']
    exact ⟨le_rfl, hnorm⟩
  · rw [mem_no_GapBiRegularLabelCover] at hg
    rcases hg with ⟨⟨hno, _⟩, hbi⟩
    have hnorm := isNorm_feigeReduction (by omega : 1 ≤ r) fallback hbs_all hxs_all hbi
    have hbound := feigeReduction_sound hr hK fallback hbs_all hxs_nodup hxs_all hbi hno
    rw [mem_no_GapMaxCoverage]
    exact ⟨⟨by linarith, hgap⟩, hnorm⟩

end SoundnessAnalysis

/-- **Feige's Optimal $(1 - 1/e + \varepsilon)$-Inapproximability of Maximum Coverage**
(Feige 1998): for every `ε > 0` with `1 - Real.exp (-1) + ε < 1`, distinguishing normalized
Maximum Coverage instances where `b` sets cover the entire ground set from instances where no `b`
sets cover more than a `(1 - Real.exp (-1) + ε)` fraction is `PromiseProblem.NPHard`. -/
theorem GapMaxCoverage_npHard {ε : ℝ} (hε : 0 < ε) (hε1 : 1 - Real.exp (-1) + ε < 1) :
    PromiseProblem.NPHard encSetCover (GapMaxCoverage 1 (1 - Real.exp (-1) + ε)) := by
  let r : ℕ := max 3 (Nat.ceil (3 / ε) + 2)
  have hr3 : 3 ≤ r := le_max_left _ _
  have hr_err : 1 / ((r : ℝ) - 1) ≤ ε / 3 := by
    have hceil : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
    have hr_ge : (Nat.ceil (3 / ε) : ℝ) + 2 ≤ r := by
      have : Nat.ceil (3 / ε) + 2 ≤ r := le_max_right _ _
      exact_mod_cast this
    have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr3; linarith
    have h3e : 3 / ε ≤ (r : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hrm1_pos]
    have hmul := mul_le_mul_of_nonneg_left h3e (by positivity : (0 : ℝ) ≤ ε / 3)
    have hsimp : ε / 3 * (3 / ε) = 1 := by field_simp
    linarith
  let K : ℕ := Nat.ceil (3 * (r : ℝ) / ε) + 1
  have hK1 : 1 ≤ K := by omega
  have hK_err : (r : ℝ) / K ≤ ε / 3 := by
    have hceil : 3 * (r : ℝ) / ε ≤ (Nat.ceil (3 * (r : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have hK_ge : 3 * (r : ℝ) / ε ≤ K := by
      have : (Nat.ceil (3 * (r : ℝ) / ε) : ℝ) + 1 = K := by push_cast [K]; rfl
      linarith
    have hK_pos : (0 : ℝ) < K := by positivity
    rw [div_le_iff₀ hK_pos]
    have hmul := mul_le_mul_of_nonneg_left hK_ge (by positivity : (0 : ℝ) ≤ ε / 3)
    have hsimp : ε / 3 * (3 * (r : ℝ) / ε) = r := by field_simp
    linarith
  let δ : ℝ := min (1 / 2) (ε / (3 * ((r : ℝ) ^ 2 * (K : ℝ) ^ 2) + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_err : (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * δ ≤ ε / 3 := by
    have hle : δ ≤ ε / (3 * ((r : ℝ) ^ 2 * (K : ℝ) ^ 2) + 1) := min_le_right _ _
    have hden_pos : (0 : ℝ) < 3 * ((r : ℝ) ^ 2 * (K : ℝ) ^ 2) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2 * (K : ℝ) ^ 2)
    have hstep : (r : ℝ) ^ 2 * (K : ℝ) ^ 2 * (ε / (3 * ((r : ℝ) ^ 2 * (K : ℝ) ^ 2) + 1)) ≤
        ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith
    exact hmul.trans hstep
  obtain ⟨ℓ, _, hnp⟩ := exists_biRegular_GapLabelCover_npHard hδ_pos hδ_lt1
  have : Nonempty (Fin ℓ → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))) :=
    ⟨fun _ ↦ ((false, fun _ ↦ false), (false, fun _ ↦ false))⟩
  have : Nonempty (Fin ℓ → Bool × (Fin 6 → Bool)) := ⟨fun _ ↦ (false, fun _ ↦ false)⟩
  exact hnp.trans (polyTimeReducible_GapBiRegularLabelCover_GapMaxCoverage
    (encPi (encPi (encPair encBool (encPi encBool)))) hr3 hK1 (by linarith) hε1)

end Papers.arxiv_1906_12334
