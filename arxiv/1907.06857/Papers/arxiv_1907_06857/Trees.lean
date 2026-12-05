module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_1907_06857.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1907_06857.TreeFold
import Papers.arxiv_1907_06857.TreeFoldTwo

/-!
# Section 4: Terminal Folding and Prioritized $\ell_\infty$-Embeddings of Weighted Trees

This file formalizes Section 4 of Filtser, Gottlieb, and Krauthgamer (`arXiv:1907.06857`):

1. **Lemma 4.1 (`lem:terminalTree`, `lem_terminal_tree`)**: Given any finite weighted tree
   `W : SimpleGraph.WeightedGraph V` (`W.graph.IsTree`) and a nonempty terminal set `K : Finset V`,
   there exist `D ≤ ⌊(2 / Real.logb 2 (3 / 2)) * Real.logb 2 K.card⌋₊`, a 1-Lipschitz embedding
   `f : V → LinfSpace D`, a finite weighted tree `W'` on `Fin m`, and a 1-Lipschitz map
   `g : V → Fin m` collapsing all of `K` to a single vertex (`(K.image g).card = 1`), such that for
   every pair `x, y : V`, either `dist (f x) (f y) = d_W(x, y)` or `d_{W'}(g x, g y) = d_W(x, y)`.
2. **Theorem 4.2 (`thm:TreePriorLinfty`, `thm_tree_priority_linfty` and
   `thm_tree_priority_linfty_seq`)**: Given any finite weighted tree `W` and any priority ordering
   `π : Fin (Fintype.card V) ≃ V`, there exists an isometric embedding `f` of `(V, d_W)` into
   `LinfSpace D` (and into sequence space `LinfSeq`) with prioritized dimension
   `β(j) = 16 * (⌈Real.logb 2 j⌉₊ + 1) = O(log j)`.
-/

namespace Papers.arxiv_1907_06857

public section

open SimpleGraph

/-! ### Section 1: $\ell_\infty$ coordinate concatenation, padding, and log bounds -/

private noncomputable def linfAppend {D₁ D₂ : ℕ} (u : LinfSpace D₁) (v : LinfSpace D₂) :
    LinfSpace (D₁ + D₂) :=
  WithLp.toLp ⊤ fun i : Fin (D₁ + D₂) ↦
    if h : i.val < D₁ then u ⟨i.val, h⟩ else v ⟨i.val - D₁, by omega⟩

private lemma dist_linfSpace_eq_zero_of_zero (u v : LinfSpace 0) : dist u v = 0 := by
  rw [dist_linfSpace_eq_sup]
  simp

private lemma dist_linfSpace_le_iff {D : ℕ} {u v : LinfSpace D} {r : ℝ} (hr : 0 ≤ r) :
    dist u v ≤ r ↔ ∀ i : Fin D, |u i - v i| ≤ r := by
  rw [dist_linfSpace_eq_sup]
  constructor
  · intro h i
    have hi : ‖u i - v i‖₊ ≤ Finset.univ.sup (fun j : Fin D ↦ ‖u j - v j‖₊) :=
      Finset.le_sup (f := fun j : Fin D ↦ ‖u j - v j‖₊) (Finset.mem_univ i)
    have hi' : (‖u i - v i‖₊ : ℝ) ≤
        ((Finset.univ.sup (fun j : Fin D ↦ ‖u j - v j‖₊) : NNReal) : ℝ) := by
      exact_mod_cast hi
    simpa [Real.norm_eq_abs] using hi'.trans h
  · intro h
    have hnn : Finset.univ.sup (fun j : Fin D ↦ ‖u j - v j‖₊) ≤ ⟨r, hr⟩ := by
      refine Finset.sup_le fun j _ ↦ ?_
      change |u j - v j| ≤ r
      exact h j
    exact_mod_cast hnn

private lemma dist_linfAppend {D₁ D₂ : ℕ} (u₁ u₂ : LinfSpace D₁) (v₁ v₂ : LinfSpace D₂) :
    dist (linfAppend u₁ v₁) (linfAppend u₂ v₂) = max (dist u₁ u₂) (dist v₁ v₂) := by
  refine le_antisymm ?_ ?_
  · rw [dist_linfSpace_le_iff (le_max_of_le_left dist_nonneg)]
    intro i
    dsimp only [linfAppend]
    by_cases h : i.val < D₁
    · simp only [h, ↓reduceDIte]
      exact (abs_sub_le_dist_linfSpace u₁ u₂ ⟨i.val, h⟩).trans (le_max_left _ _)
    · simp only [h, ↓reduceDIte]
      exact (abs_sub_le_dist_linfSpace v₁ v₂ ⟨i.val - D₁, by omega⟩).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [dist_linfSpace_le_iff dist_nonneg]
      intro i
      have h := abs_sub_le_dist_linfSpace (linfAppend u₁ v₁) (linfAppend u₂ v₂)
        ⟨i.val, by omega⟩
      simpa [linfAppend, i.isLt] using h
    · rw [dist_linfSpace_le_iff dist_nonneg]
      intro j
      have h := abs_sub_le_dist_linfSpace (linfAppend u₁ v₁) (linfAppend u₂ v₂)
        ⟨D₁ + j.val, by omega⟩
      have hnot : ¬ (D₁ + j.val < D₁) := by omega
      have hsub : D₁ + j.val - D₁ = j.val := by omega
      simpa [linfAppend, hnot, hsub] using h

private noncomputable def linfPad {D₁ D₂ : ℕ} (_hle : D₁ ≤ D₂) (u : LinfSpace D₁) :
    LinfSpace D₂ :=
  WithLp.toLp ⊤ fun i : Fin D₂ ↦ if h : i.val < D₁ then u ⟨i.val, h⟩ else 0

private lemma dist_linfPad {D₁ D₂ : ℕ} (hle : D₁ ≤ D₂) (u v : LinfSpace D₁) :
    dist (linfPad hle u) (linfPad hle v) = dist u v := by
  refine le_antisymm ?_ ?_
  · rw [dist_linfSpace_le_iff dist_nonneg]
    intro i
    dsimp only [linfPad]
    by_cases h : i.val < D₁
    · simp only [h, ↓reduceDIte]; exact abs_sub_le_dist_linfSpace u v ⟨i.val, h⟩
    · simp only [h, ↓reduceDIte, sub_self, abs_zero]; exact dist_nonneg
  · rw [dist_linfSpace_le_iff dist_nonneg]
    intro i
    have h := abs_sub_le_dist_linfSpace (linfPad hle u) (linfPad hle v) ⟨i.val, by omega⟩
    simpa [linfPad, i.isLt] using h

private lemma linfPad_zero {D₁ D₂ : ℕ} (hle : D₁ ≤ D₂) :
    linfPad hle (0 : LinfSpace D₁) = 0 := by
  ext i; simp [linfPad]

private noncomputable def linfOne (r : ℝ) : LinfSpace 1 :=
  WithLp.toLp ⊤ fun _ : Fin 1 ↦ r

private lemma dist_linfOne (r₁ r₂ : ℝ) : dist (linfOne r₁) (linfOne r₂) = |r₁ - r₂| := by
  refine le_antisymm ?_ ?_
  · rw [dist_linfSpace_le_iff (abs_nonneg _)]
    intro i; simp [linfOne]
  · have h := abs_sub_le_dist_linfSpace (linfOne r₁) (linfOne r₂) 0
    simpa [linfOne] using h

private lemma logb_two_three_halves_pos : 0 < Real.logb 2 (3 / 2) :=
  Real.logb_pos (by norm_num) (by norm_num)

private lemma logb_two_three_halves_gt_half : (1 / 2 : ℝ) < Real.logb 2 (3 / 2) := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]

private lemma logb_two_three_halves_lt_one : Real.logb 2 (3 / 2) < 1 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

private lemma tree_const_bounds :
    (2 : ℝ) < 2 / Real.logb 2 (3 / 2) ∧ 2 / Real.logb 2 (3 / 2) < 4 := by
  have hpos := logb_two_three_halves_pos
  have hgt := logb_two_three_halves_gt_half
  have hlt := logb_two_three_halves_lt_one
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

private lemma nat_clog_two_le_ceil_logb (j : ℕ) (hj : 1 ≤ j) :
    Nat.clog 2 j ≤ ⌈Real.logb 2 (j : ℝ)⌉₊ := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hle_log : Real.logb 2 (j : ℝ) ≤ (⌈Real.logb 2 (j : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hpow : (j : ℝ) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (j : ℝ)⌉₊ : ℝ) := by
    calc (j : ℝ) = (2 : ℝ) ^ Real.logb 2 (j : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hj_pos).symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 (j : ℝ)⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_log
  rw [Real.rpow_natCast] at hpow
  exact_mod_cast hpow

/-! ### Section 2: Lemma 4.1 (`lem:terminalTree`) -/

/-- Strong-induction core of **Lemma 4.1 (`lem:terminalTree`)** on `Fin n`. -/
private theorem lem_terminal_tree_fin (k : ℕ) :
    ∀ {n : ℕ} (W : WeightedGraph (Fin n)) (_ : W.graph.IsTree) (K : Finset (Fin n)),
      K.Nonempty → K.card ≤ k →
      ∃ (D : ℕ) (f : Fin n → LinfSpace D) (m : ℕ) (W' : WeightedGraph (Fin m))
        (_ : W'.graph.IsTree) (g : Fin n → Fin m),
        D ≤ ⌊(2 / Real.logb 2 (3 / 2)) * Real.logb 2 (K.card : ℝ)⌋₊ ∧
        (∀ x y : Fin n, dist (f x) (f y) ≤ vertexDist W.graph W.weight x y) ∧
        (∀ x y : Fin n, vertexDist W'.graph W'.weight (g x) (g y) ≤
          vertexDist W.graph W.weight x y) ∧
        (∀ x y : Fin n, dist (f x) (f y) = vertexDist W.graph W.weight x y ∨
          vertexDist W'.graph W'.weight (g x) (g y) = vertexDist W.graph W.weight x y) ∧
        ∃ r : Fin m, ∀ x ∈ K, g x = r := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n W hT K hK_ne hK_le
    set a : ℝ := 2 / Real.logb 2 (3 / 2)
    have ha_gt2 : 2 < a := tree_const_bounds.1
    -- Case `K.card = 1`: trivial null embedding and identity map.
    by_cases hcard1 : K.card = 1
    · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨0, fun _ ↦ 0, n, W, hT, id, Nat.zero_le _, ?_, ?_, ?_, ⟨t, fun x hx ↦ by
        rw [ht, Finset.mem_singleton] at hx; exact hx⟩⟩
      · intro x y
        rw [dist_linfSpace_eq_zero_of_zero]
        exact vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) x y
      · intro x y; exact le_rfl
      · intro x y; exact Or.inr rfl
    -- Case `K.card = 2`: invoke `lem_terminal_tree_two`.
    by_cases hcard2 : K.card = 2
    · obtain ⟨t₁, t₂, hne, hKeq⟩ := Finset.card_eq_two.mp hcard2
      obtain ⟨f₁, m, W', hT', g, hf₁_lip, hg_lip, hpres, hgt⟩ :=
        lem_terminal_tree_two W hT hne
      have hdim : 1 ≤ ⌊a * Real.logb 2 (K.card : ℝ)⌋₊ := by
        rw [hcard2]
        refine Nat.le_floor ?_
        rw [Nat.cast_one, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one]
        linarith
      refine ⟨1, fun x ↦ linfOne (f₁ x), m, W', hT', g, hdim, ?_, hg_lip, ?_, ⟨g t₁, fun x hx ↦ ?_⟩⟩
      · intro x y; rw [dist_linfOne]; exact hf₁_lip x y
      · intro x y; rw [dist_linfOne]; exact hpres x y
      · rw [hKeq, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rfl
        · exact hgt.symm
    -- Inductive case `K.card ≥ 3`: balanced `2/3`-separator split + gluing + 2-terminal fold.
    have hK_ge3 : 3 ≤ K.card := by
      have hpos := hK_ne.card_pos
      omega
    obtain ⟨s, V₁, V₂, K₁, K₂, hsV₁, hsV₂, hV12_u, hV12_i, hK₁V₁, hK₂V₂, hK12_u, _,
      hK1_pos, hK1_ub, hK2_pos, hK2_ub, hT₁_ind, hT₂_ind, hcross_dist⟩ :=
      exists_balanced_split W hT K hK_ge3
    -- Induced weighted trees on `Fin V₁.card` and `Fin V₂.card`.
    let W₁_sub : WeightedGraph ↥(V₁ : Set (Fin n)) :=
      { graph := W.graph.induce (V₁ : Set (Fin n))
        weight := fun e ↦ W.weight (e.map Subtype.val)
        weight_pos := fun u v h ↦ W.weight_pos h
        connected := hT₁_ind.connected }
    let W₂_sub : WeightedGraph ↥(V₂ : Set (Fin n)) :=
      { graph := W.graph.induce (V₂ : Set (Fin n))
        weight := fun e ↦ W.weight (e.map Subtype.val)
        weight_pos := fun u v h ↦ W.weight_pos h
        connected := hT₂_ind.connected }
    have hdist_sub₁ : ∀ u v : ↥(V₁ : Set (Fin n)),
        vertexDist W₁_sub.graph W₁_sub.weight u v = vertexDist W.graph W.weight u.1 v.1 := by
      intro u v
      let φ : W₁_sub.graph →g W.graph := ⟨Subtype.val, fun h ↦ h⟩
      exact (vertexDist_map_of_injective_hom_isTree W₁_sub hT₁_ind W hT φ Subtype.val_injective
        (fun _ _ _ ↦ rfl) u v).symm
    have hdist_sub₂ : ∀ u v : ↥(V₂ : Set (Fin n)),
        vertexDist W₂_sub.graph W₂_sub.weight u v = vertexDist W.graph W.weight u.1 v.1 := by
      intro u v
      let φ : W₂_sub.graph →g W.graph := ⟨Subtype.val, fun h ↦ h⟩
      exact (vertexDist_map_of_injective_hom_isTree W₂_sub hT₂_ind W hT φ Subtype.val_injective
        (fun _ _ _ ↦ rfl) u v).symm
    let e₁ : ↥(V₁ : Set (Fin n)) ≃ Fin (Fintype.card ↥(V₁ : Set (Fin n))) := Fintype.equivFin _
    let e₂ : ↥(V₂ : Set (Fin n)) ≃ Fin (Fintype.card ↥(V₂ : Set (Fin n))) := Fintype.equivFin _
    let W₁ := weightedGraphEquiv W₁_sub e₁
    let W₂ := weightedGraphEquiv W₂_sub e₂
    have hT₁ := weightedGraphEquiv_isTree W₁_sub hT₁_ind e₁
    have hT₂ := weightedGraphEquiv_isTree W₂_sub hT₂_ind e₂
    let K₁' : Finset _ := K₁.attach.image fun x ↦ e₁ ⟨x.1, hK₁V₁ x.2⟩
    let K₂' : Finset _ := K₂.attach.image fun x ↦ e₂ ⟨x.1, hK₂V₂ x.2⟩
    have hK1'_card : K₁'.card = K₁.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro a b hab
      exact Subtype.ext (congrArg (fun x : ↥V₁ ↦ x.1) (e₁.injective hab))
    have hK2'_card : K₂'.card = K₂.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro a b hab
      exact Subtype.ext (congrArg (fun x : ↥V₂ ↦ x.1) (e₂.injective hab))
    have hK1'_ne : K₁'.Nonempty := Finset.card_pos.mp (by omega)
    have hK2'_ne : K₂'.Nonempty := Finset.card_pos.mp (by omega)
    have hK1_lt : K₁'.card < k := by omega
    have hK2_lt : K₂'.card < k := by omega
    -- Invoke IH on `W₁` and `W₂`.
    obtain ⟨D₁, f₁, m₁, T₁, hTT₁, g₁, hD₁_ub, hf₁_lip, hg₁_lip, hpres₁, r₁, hr₁⟩ :=
      ih K₁'.card hK1_lt W₁ hT₁ K₁' hK1'_ne le_rfl
    obtain ⟨D₂, f₂, m₂, T₂, hTT₂, g₂, hD₂_ub, hf₂_lip, hg₂_lip, hpres₂, r₂, hr₂⟩ :=
      ih K₂'.card hK2_lt W₂ hT₂ K₂' hK2'_ne le_rfl
    -- Bound `D₀ := max D₁ D₂` so `D₀ + 2 ≤ ⌊a * log₂ |K|⌋₊`.
    let D₀ : ℕ := max D₁ D₂
    have hD₀_bound : D₀ + 2 ≤ ⌊a * Real.logb 2 (K.card : ℝ)⌋₊ := by
      have hlog_step : ∀ {c : ℕ}, 1 ≤ c → 3 * c ≤ 2 * K.card →
          ⌊a * Real.logb 2 (c : ℝ)⌋₊ + 2 ≤ ⌊a * Real.logb 2 (K.card : ℝ)⌋₊ := by
        intro c hc1 hcub
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
        have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast (by omega : 0 < K.card)
        have hc_le : (c : ℝ) ≤ (2 / 3 : ℝ) * (K.card : ℝ) := by
          have : (3 : ℝ) * (c : ℝ) ≤ 2 * (K.card : ℝ) := by exact_mod_cast hcub
          linarith
        have hlog_le : Real.logb 2 (c : ℝ) ≤ Real.logb 2 ((2 / 3 : ℝ) * (K.card : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hc_pos hc_le
        have hlog_split : Real.logb 2 ((2 / 3 : ℝ) * (K.card : ℝ)) =
            Real.logb 2 (K.card : ℝ) - Real.logb 2 (3 / 2) := by
          rw [Real.logb_mul (by norm_num) hK_pos.ne',
            show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.logb_inv]
          ring
        have hsum_eq : a * Real.logb 2 ((2 / 3 : ℝ) * (K.card : ℝ)) + 2 =
            a * Real.logb 2 (K.card : ℝ) := by
          rw [hlog_split]
          dsimp only [a]
          have hne0 := logb_two_three_halves_pos.ne'
          field_simp [hne0]
          ring
        have ha_nn : 0 ≤ a := by linarith
        have hlog_nn : 0 ≤ Real.logb 2 (c : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast hc1)
        refine Nat.le_floor ?_
        push_cast
        have hfl := Nat.floor_le (mul_nonneg ha_nn hlog_nn)
        nlinarith
      have h1 : D₁ + 2 ≤ ⌊a * Real.logb 2 (K.card : ℝ)⌋₊ :=
        (Nat.add_le_add_right hD₁_ub 2).trans (by rw [hK1'_card]; exact hlog_step hK1_pos hK1_ub)
      have h2 : D₂ + 2 ≤ ⌊a * Real.logb 2 (K.card : ℝ)⌋₊ :=
        (Nat.add_le_add_right hD₂_ub 2).trans (by rw [hK2'_card]; exact hlog_step hK2_pos hK2_ub)
      dsimp only [D₀]
      omega
    -- Translate and pad `f₁`, `f₂` to `D₀` coordinates so both map `s` to `0`.
    let s₁ := e₁ ⟨s, hsV₁⟩
    let s₂ := e₂ ⟨s, hsV₂⟩
    let f₁' (u : ↥(V₁ : Set (Fin n))) : LinfSpace D₀ :=
      linfPad (le_max_left D₁ D₂) (f₁ (e₁ u) - f₁ s₁)
    let f₂' (u : ↥(V₂ : Set (Fin n))) : LinfSpace D₀ :=
      linfPad (le_max_right D₁ D₂) (f₂ (e₂ u) - f₂ s₂)
    have hf₁'_dist : ∀ u v : ↥(V₁ : Set (Fin n)),
        dist (f₁' u) (f₁' v) = dist (f₁ (e₁ u)) (f₁ (e₁ v)) := fun u v ↦ by
      dsimp only [f₁']; rw [dist_linfPad, dist_sub_right]
    have hf₂'_dist : ∀ u v : ↥(V₂ : Set (Fin n)),
        dist (f₂' u) (f₂' v) = dist (f₂ (e₂ u)) (f₂ (e₂ v)) := fun u v ↦ by
      dsimp only [f₂']; rw [dist_linfPad, dist_sub_right]
    have hf₁'_s : f₁' ⟨s, hsV₁⟩ = 0 := by simp [f₁', s₁, linfPad_zero]
    have hf₂'_s : f₂' ⟨s, hsV₂⟩ = 0 := by simp [f₂', s₂, linfPad_zero]
    have hV_mem : ∀ x : Fin n, x ∈ V₁ ∨ x ∈ V₂ := fun x ↦ by
      have : x ∈ V₁ ∪ V₂ := by rw [hV12_u]; exact Finset.mem_univ x
      exact Finset.mem_union.mp this
    let f' (x : Fin n) : LinfSpace D₀ :=
      if hx : x ∈ V₁ then f₁' ⟨x, hx⟩
      else f₂' ⟨x, (hV_mem x).resolve_left hx⟩
    have hf'_V₁ : ∀ (x : Fin n) (hx : x ∈ V₁), f' x = f₁' ⟨x, hx⟩ := fun x hx ↦ by
      simp [f', hx]
    have hf'_V₂ : ∀ (x : Fin n) (hx : x ∈ V₂), f' x = f₂' ⟨x, hx⟩ := fun x hx ↦ by
      by_cases hx1 : x ∈ V₁
      · have hxs : x = s := by
          have : x ∈ V₁ ∩ V₂ := Finset.mem_inter.mpr ⟨hx1, hx⟩
          rw [hV12_i, Finset.mem_singleton] at this; exact this
        subst hxs; simp [f', hsV₁, hf₁'_s, hf₂'_s]
      · simp [f', hx1]
    have hf'_lip : ∀ x y : Fin n, dist (f' x) (f' y) ≤ vertexDist W.graph W.weight x y := by
      intro x y
      rcases hV_mem x with hx1 | hx2 <;> rcases hV_mem y with hy1 | hy2
      · rw [hf'_V₁ x hx1, hf'_V₁ y hy1, hf₁'_dist]
        exact (hf₁_lip (e₁ ⟨x, hx1⟩) (e₁ ⟨y, hy1⟩)).trans_eq (by
          rw [weightedGraphEquiv_vertexDist W₁_sub hT₁_ind e₁, hdist_sub₁])
      · have h1 : dist (f' x) (f' s) ≤ vertexDist W.graph W.weight x s := by
          rw [hf'_V₁ x hx1, hf'_V₁ s hsV₁, hf₁'_dist]
          exact (hf₁_lip (e₁ ⟨x, hx1⟩) (e₁ ⟨s, hsV₁⟩)).trans_eq (by
            rw [weightedGraphEquiv_vertexDist W₁_sub hT₁_ind e₁, hdist_sub₁])
        have h2 : dist (f' s) (f' y) ≤ vertexDist W.graph W.weight s y := by
          rw [hf'_V₂ s hsV₂, hf'_V₂ y hy2, hf₂'_dist]
          exact (hf₂_lip (e₂ ⟨s, hsV₂⟩) (e₂ ⟨y, hy2⟩)).trans_eq (by
            rw [weightedGraphEquiv_vertexDist W₂_sub hT₂_ind e₂, hdist_sub₂])
        have hEq := hcross_dist x hx1 y hy2
        linarith [dist_triangle (f' x) (f' s) (f' y)]
      · have h1 : dist (f' x) (f' s) ≤ vertexDist W.graph W.weight x s := by
          rw [hf'_V₂ x hx2, hf'_V₂ s hsV₂, hf₂'_dist]
          exact (hf₂_lip (e₂ ⟨x, hx2⟩) (e₂ ⟨s, hsV₂⟩)).trans_eq (by
            rw [weightedGraphEquiv_vertexDist W₂_sub hT₂_ind e₂, hdist_sub₂])
        have h2 : dist (f' s) (f' y) ≤ vertexDist W.graph W.weight s y := by
          rw [hf'_V₁ s hsV₁, hf'_V₁ y hy1, hf₁'_dist]
          exact (hf₁_lip (e₁ ⟨s, hsV₁⟩) (e₁ ⟨y, hy1⟩)).trans_eq (by
            rw [weightedGraphEquiv_vertexDist W₁_sub hT₁_ind e₁, hdist_sub₁])
        have hEq := hcross_dist y hy1 x hx2
        have hc1 : vertexDist W.graph W.weight y x = vertexDist W.graph W.weight x y :=
          vertexDist_comm y x
        have hc2 : vertexDist W.graph W.weight y s = vertexDist W.graph W.weight s y :=
          vertexDist_comm y s
        have hc3 : vertexDist W.graph W.weight s x = vertexDist W.graph W.weight x s :=
          vertexDist_comm s x
        linarith [dist_triangle (f' x) (f' s) (f' y)]
      · rw [hf'_V₂ x hx2, hf'_V₂ y hy2, hf₂'_dist]
        exact (hf₂_lip (e₂ ⟨x, hx2⟩) (e₂ ⟨y, hy2⟩)).trans_eq (by
          rw [weightedGraphEquiv_vertexDist W₂_sub hT₂_ind e₂, hdist_sub₂])
    -- Separator coordinate `h_s`.
    let hs_coord (x : Fin n) : ℝ :=
      if x ∈ V₁ then vertexDist W.graph W.weight x s else -(vertexDist W.graph W.weight x s)
    have hhs_lip : ∀ x y : Fin n, |hs_coord x - hs_coord y| ≤ vertexDist W.graph W.weight x y := by
      intro x y
      by_cases hx1 : x ∈ V₁ <;> by_cases hy1 : y ∈ V₁
      · simp only [hs_coord, hx1, hy1, ↓reduceIte, abs_le]
        have ht1 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
          (W.connected x y) (W.connected y s)
        have ht2 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
          (W.connected y x) (W.connected x s)
        have hc : vertexDist W.graph W.weight y x = vertexDist W.graph W.weight x y :=
          vertexDist_comm y x
        constructor <;> linarith
      · have hy2 : y ∈ V₂ := (hV_mem y).resolve_left hy1
        simp only [hs_coord, hx1, hy1, ↓reduceIte, sub_neg_eq_add]
        have hEq := hcross_dist x hx1 y hy2
        have hc : vertexDist W.graph W.weight y s = vertexDist W.graph W.weight s y :=
          vertexDist_comm y s
        have hnn := vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) x y
        rw [hc, ← hEq, abs_of_nonneg hnn]
      · have hx2 : x ∈ V₂ := (hV_mem x).resolve_left hx1
        simp only [hs_coord, hx1, hy1, ↓reduceIte]
        have hEq := hcross_dist y hy1 x hx2
        have hc1 : vertexDist W.graph W.weight y x = vertexDist W.graph W.weight x y :=
          vertexDist_comm y x
        have hc2 : vertexDist W.graph W.weight x s = vertexDist W.graph W.weight s x :=
          vertexDist_comm x s
        have hnn := vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) x y
        rw [show -(vertexDist W.graph W.weight x s) - vertexDist W.graph W.weight y s =
            -(vertexDist W.graph W.weight y s + vertexDist W.graph W.weight s x) by linarith,
          abs_neg, ← hEq, hc1, abs_of_nonneg hnn]
      · simp only [hs_coord, hx1, hy1, ↓reduceIte, sub_neg_eq_add, abs_le]
        have ht1 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
          (W.connected x y) (W.connected y s)
        have ht2 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
          (W.connected y x) (W.connected x s)
        have hc : vertexDist W.graph W.weight y x = vertexDist W.graph W.weight x y :=
          vertexDist_comm y x
        constructor <;> linarith
    have hhs_cross : ∀ x ∈ V₁, ∀ y ∈ V₂,
        |hs_coord x - hs_coord y| = vertexDist W.graph W.weight x y := by
      intro x hx1 y hy2
      by_cases hy1 : y ∈ V₁
      · have hys : y = s := by
          have : y ∈ V₁ ∩ V₂ := Finset.mem_inter.mpr ⟨hy1, hy2⟩
          rw [hV12_i, Finset.mem_singleton] at this; exact this
        rw [hys]
        simp only [hs_coord, hx1, hsV₁, ↓reduceIte,
          vertexDist_self (fun _ _ h ↦ W.weight_nonneg h), sub_zero]
        exact abs_of_nonneg (vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) x s)
      · simp only [hs_coord, hx1, hy1, ↓reduceIte, sub_neg_eq_add]
        have hEq := hcross_dist x hx1 y hy2
        have hc : vertexDist W.graph W.weight y s = vertexDist W.graph W.weight s y :=
          vertexDist_comm y s
        have hnn := vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) x y
        rw [hc, ← hEq, abs_of_nonneg hnn]
    let f_tilde (x : Fin n) : LinfSpace (D₀ + 1) := linfAppend (f' x) (linfOne (hs_coord x))
    -- Glue `T₁` and `T₂` at `g₁ s₁` and `g₂ s₂`.
    obtain ⟨m_gl, T_gl, hT_gl, ι₁, ι₂, hι_root, hι₁_dist, hι₂_dist, hι_cross⟩ :=
      glueTrees T₁ hTT₁ (g₁ s₁) T₂ hTT₂ (g₂ s₂)
    let g_tilde (x : Fin n) : Fin m_gl :=
      if hx : x ∈ V₁ then ι₁ (g₁ (e₁ ⟨x, hx⟩))
      else ι₂ (g₂ (e₂ ⟨x, (hV_mem x).resolve_left hx⟩))
    have hg_tilde_V₁ : ∀ (x : Fin n) (hx : x ∈ V₁), g_tilde x = ι₁ (g₁ (e₁ ⟨x, hx⟩)) :=
      fun x hx ↦ by simp [g_tilde, hx]
    have hg_tilde_V₂ : ∀ (x : Fin n) (hx : x ∈ V₂), g_tilde x = ι₂ (g₂ (e₂ ⟨x, hx⟩)) := by
      intro x hx
      by_cases hx1 : x ∈ V₁
      · have hxs : x = s := by
          have : x ∈ V₁ ∩ V₂ := Finset.mem_inter.mpr ⟨hx1, hx⟩
          rw [hV12_i, Finset.mem_singleton] at this; exact this
        subst hxs; simp [g_tilde, hsV₁, s₁, s₂, hι_root]
      · simp [g_tilde, hx1]
    have hg_tilde_lip : ∀ x y : Fin n,
        vertexDist T_gl.graph T_gl.weight (g_tilde x) (g_tilde y) ≤
          vertexDist W.graph W.weight x y := by
      intro x y
      rcases hV_mem x with hx1 | hx2 <;> rcases hV_mem y with hy1 | hy2
      · rw [hg_tilde_V₁ x hx1, hg_tilde_V₁ y hy1, hι₁_dist]
        exact (hg₁_lip _ _).trans_eq (by
          rw [weightedGraphEquiv_vertexDist W₁_sub hT₁_ind e₁, hdist_sub₁])
      · rw [hg_tilde_V₁ x hx1, hg_tilde_V₂ y hy2]
        have h1 := hι_cross (g₁ (e₁ ⟨x, hx1⟩)) (g₂ (e₂ ⟨y, hy2⟩))
        have h2 : vertexDist T₁.graph T₁.weight (g₁ (e₁ ⟨x, hx1⟩)) (g₁ s₁) ≤
            vertexDist W.graph W.weight x s :=
          (hg₁_lip _ _).trans_eq (by
            rw [weightedGraphEquiv_vertexDist W₁_sub hT₁_ind e₁, hdist_sub₁])
        have h3 : vertexDist T₂.graph T₂.weight (g₂ s₂) (g₂ (e₂ ⟨y, hy2⟩)) ≤
            vertexDist W.graph W.weight s y :=
          (hg₂_lip _ _).trans_eq (by
            rw [weightedGraphEquiv_vertexDist W₂_sub hT₂_ind e₂, hdist_sub₂])
        rw [hcross_dist x hx1 y hy2]; linarith
      · rw [vertexDist_comm, hg_tilde_V₁ y hy1, hg_tilde_V₂ x hx2]
        have h1 := hι_cross (g₁ (e₁ ⟨y, hy1⟩)) (g₂ (e₂ ⟨x, hx2⟩))
        have h2 : vertexDist T₁.graph T₁.weight (g₁ (e₁ ⟨y, hy1⟩)) (g₁ s₁) ≤
            vertexDist W.graph W.weight y s :=
          (hg₁_lip _ _).trans_eq (by
            rw [weightedGraphEquiv_vertexDist W₁_sub hT₁_ind e₁, hdist_sub₁])
        have h3 : vertexDist T₂.graph T₂.weight (g₂ s₂) (g₂ (e₂ ⟨x, hx2⟩)) ≤
            vertexDist W.graph W.weight s x :=
          (hg₂_lip _ _).trans_eq (by
            rw [weightedGraphEquiv_vertexDist W₂_sub hT₂_ind e₂, hdist_sub₂])
        have hEq := hcross_dist y hy1 x hx2
        have hc : vertexDist W.graph W.weight y x = vertexDist W.graph W.weight x y :=
          vertexDist_comm y x
        linarith
      · rw [hg_tilde_V₂ x hx2, hg_tilde_V₂ y hy2, hι₂_dist]
        exact (hg₂_lip _ _).trans_eq (by
          rw [weightedGraphEquiv_vertexDist W₂_sub hT₂_ind e₂, hdist_sub₂])
    have hf_tilde_lip : ∀ x y : Fin n,
        dist (f_tilde x) (f_tilde y) ≤ vertexDist W.graph W.weight x y := fun x y ↦ by
      dsimp only [f_tilde]
      rw [dist_linfAppend, dist_linfOne]
      exact max_le (hf'_lip x y) (hhs_lip x y)
    have htilde_pres : ∀ x y : Fin n,
        dist (f_tilde x) (f_tilde y) = vertexDist W.graph W.weight x y ∨
          vertexDist T_gl.graph T_gl.weight (g_tilde x) (g_tilde y) =
            vertexDist W.graph W.weight x y := by
      intro x y
      rcases hV_mem x with hx1 | hx2 <;> rcases hV_mem y with hy1 | hy2
      · rcases hpres₁ (e₁ ⟨x, hx1⟩) (e₁ ⟨y, hy1⟩) with h1 | h2
        · left
          refine le_antisymm (hf_tilde_lip x y) ?_
          dsimp only [f_tilde]
          rw [dist_linfAppend, hf'_V₁ x hx1, hf'_V₁ y hy1, hf₁'_dist, h1,
            weightedGraphEquiv_vertexDist W₁_sub hT₁_ind e₁, hdist_sub₁]
          exact le_max_left _ _
        · right
          rw [hg_tilde_V₁ x hx1, hg_tilde_V₁ y hy1, hι₁_dist, h2,
            weightedGraphEquiv_vertexDist W₁_sub hT₁_ind e₁, hdist_sub₁]
      · left
        refine le_antisymm (hf_tilde_lip x y) ?_
        dsimp only [f_tilde]
        rw [dist_linfAppend, dist_linfOne, hhs_cross x hx1 y hy2]
        exact le_max_right _ _
      · left
        refine le_antisymm (hf_tilde_lip x y) ?_
        dsimp only [f_tilde]
        rw [dist_linfAppend, dist_linfOne, abs_sub_comm, hhs_cross y hy1 x hx2, vertexDist_comm]
        exact le_max_right _ _
      · rcases hpres₂ (e₂ ⟨x, hx2⟩) (e₂ ⟨y, hy2⟩) with h1 | h2
        · left
          refine le_antisymm (hf_tilde_lip x y) ?_
          dsimp only [f_tilde]
          rw [dist_linfAppend, hf'_V₂ x hx2, hf'_V₂ y hy2, hf₂'_dist, h1,
            weightedGraphEquiv_vertexDist W₂_sub hT₂_ind e₂, hdist_sub₂]
          exact le_max_left _ _
        · right
          rw [hg_tilde_V₂ x hx2, hg_tilde_V₂ y hy2, hι₂_dist, h2,
            weightedGraphEquiv_vertexDist W₂_sub hT₂_ind e₂, hdist_sub₂]
    -- All terminals in `K` map under `g_tilde` to `{ι₁ r₁, ι₂ r₂}`.
    have hK_two : ∀ x ∈ K, g_tilde x = ι₁ r₁ ∨ g_tilde x = ι₂ r₂ := by
      intro x hx
      rw [← hK12_u, Finset.mem_union] at hx
      rcases hx with hx1 | hx2
      · left
        rw [hg_tilde_V₁ x (hK₁V₁ hx1)]
        have hm : e₁ ⟨x, hK₁V₁ hx1⟩ ∈ K₁' :=
          Finset.mem_image.mpr ⟨⟨x, hx1⟩, Finset.mem_attach _ _, rfl⟩
        rw [hr₁ _ hm]
      · right
        rw [hg_tilde_V₂ x (hK₂V₂ hx2)]
        have hm : e₂ ⟨x, hK₂V₂ hx2⟩ ∈ K₂' :=
          Finset.mem_image.mpr ⟨⟨x, hx2⟩, Finset.mem_attach _ _, rfl⟩
        rw [hr₂ _ hm]
    -- Collapse `{ι₁ r₁, ι₂ r₂}` via `lem_terminal_tree_two` if distinct!
    by_cases hreq : ι₁ r₁ = ι₂ r₂
    · refine ⟨D₀ + 1, f_tilde, m_gl, T_gl, hT_gl, g_tilde, by omega,
        hf_tilde_lip, hg_tilde_lip, htilde_pres, ⟨ι₁ r₁, fun x hx ↦ ?_⟩⟩
      rcases hK_two x hx with h | h
      · exact h
      · exact h.trans hreq.symm
    · obtain ⟨f_hat, m_out, T_out, hT_out, g_hat, hf_hat_lip, hg_hat_lip, hpres_hat, hghat_eq⟩ :=
        lem_terminal_tree_two T_gl hT_gl hreq
      let f_out (x : Fin n) : LinfSpace (D₀ + 1 + 1) :=
        linfAppend (f_tilde x) (linfOne (f_hat (g_tilde x)))
      let g_out (x : Fin n) : Fin m_out := g_hat (g_tilde x)
      have hf_out_lip : ∀ x y : Fin n,
          dist (f_out x) (f_out y) ≤ vertexDist W.graph W.weight x y := fun x y ↦ by
        dsimp only [f_out]
        rw [dist_linfAppend, dist_linfOne]
        exact max_le (hf_tilde_lip x y) ((hf_hat_lip _ _).trans (hg_tilde_lip x y))
      have hg_out_lip : ∀ x y : Fin n,
          vertexDist T_out.graph T_out.weight (g_out x) (g_out y) ≤
            vertexDist W.graph W.weight x y := fun x y ↦
        (hg_hat_lip _ _).trans (hg_tilde_lip x y)
      refine ⟨D₀ + 1 + 1, f_out, m_out, T_out, hT_out, g_out, by omega,
        hf_out_lip, hg_out_lip, ?_, ⟨g_hat (ι₁ r₁), fun x hx ↦ ?_⟩⟩
      · intro x y
        rcases htilde_pres x y with h1 | h2
        · left
          refine le_antisymm (hf_out_lip x y) ?_
          dsimp only [f_out]; rw [dist_linfAppend, h1]; exact le_max_left _ _
        · rcases hpres_hat (g_tilde x) (g_tilde y) with h3 | h4
          · left
            refine le_antisymm (hf_out_lip x y) ?_
            dsimp only [f_out]; rw [dist_linfAppend, dist_linfOne, h3, h2]; exact le_max_right _ _
          · right; exact h4.trans h2
      · dsimp only [g_out]
        rcases hK_two x hx with h | h
        · rw [h]
        · rw [h, hghat_eq]

/-- **Lemma 4.1 (`lem:terminalTree`)**: Given a finite weighted tree `W` on `V` (`W.graph.IsTree`)
and a nonempty terminal set `K : Finset V`, there exist a dimension
`D ≤ ⌊(2 / Real.logb 2 (3 / 2)) * Real.logb 2 K.card⌋₊`, a 1-Lipschitz embedding
`f : V → LinfSpace D`, a finite weighted tree `W'` on `Fin m`, and a 1-Lipschitz map
`g : V → Fin m` mapping all of `K` to a single vertex (`(K.image g).card = 1`), such that for
every `x, y : V`, either `dist (f x) (f y) = d_W(x, y)` or `d_{W'}(g x, g y) = d_W(x, y)`. -/
theorem lem_terminal_tree {V : Type*} [Finite V]
    (W : WeightedGraph V) (hT : W.graph.IsTree) (K : Finset V) (hK : K.Nonempty) :
    ∃ (D : ℕ) (f : V → LinfSpace D) (m : ℕ) (W' : WeightedGraph (Fin m))
      (_ : W'.graph.IsTree) (g : V → Fin m),
      D ≤ ⌊(2 / Real.logb 2 (3 / 2)) * Real.logb 2 (K.card : ℝ)⌋₊ ∧
      (∀ x y : V, dist (f x) (f y) ≤ vertexDist W.graph W.weight x y) ∧
      (∀ x y : V, vertexDist W'.graph W'.weight (g x) (g y) ≤
        vertexDist W.graph W.weight x y) ∧
      (∀ x y : V, dist (f x) (f y) = vertexDist W.graph W.weight x y ∨
        vertexDist W'.graph W'.weight (g x) (g y) = vertexDist W.graph W.weight x y) ∧
      (K.image g).card = 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let W_fin := weightedGraphEquiv W e
  have hT_fin := weightedGraphEquiv_isTree W hT e
  let K_fin : Finset (Fin (Fintype.card V)) := K.image e
  have hK_card : K_fin.card = K.card := Finset.card_image_of_injective K e.injective
  have hK_ne : K_fin.Nonempty := hK.image e
  obtain ⟨D, f_fin, m, W', hT', g_fin, hD, hf_lip, hg_lip, hpres, r, hr⟩ :=
    lem_terminal_tree_fin K_fin.card W_fin hT_fin K_fin hK_ne le_rfl
  refine ⟨D, f_fin ∘ e, m, W', hT', g_fin ∘ e, hK_card ▸ hD, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h := hf_lip (e x) (e y)
    rwa [weightedGraphEquiv_vertexDist W hT e x y] at h
  · intro x y
    have h := hg_lip (e x) (e y)
    rwa [weightedGraphEquiv_vertexDist W hT e x y] at h
  · intro x y
    have h := hpres (e x) (e y)
    rwa [weightedGraphEquiv_vertexDist W hT e x y] at h
  · have himg : K.image (g_fin ∘ e) = {r} := by
      ext z
      simp only [Finset.mem_image, Function.comp_apply, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hr (e x) (Finset.mem_image_of_mem e hx)
      · rintro rfl
        obtain ⟨x₀, hx₀⟩ := hK
        exact ⟨x₀, hx₀, hr (e x₀) (Finset.mem_image_of_mem e hx₀)⟩
    rw [himg, Finset.card_singleton]

/-! ### Section 3: Theorem 4.2 (`thm:TreePriorLinfty`) -/

/-- Iterative prefix-collapse step for **Theorem 4.2 (`thm:TreePriorLinfty`)** on `Fin n`. -/
private lemma tree_priority_iter {n : ℕ} (W : WeightedGraph (Fin n)) (hT : W.graph.IsTree)
    (step : ℕ) :
    ∃ (D : ℕ) (f : Fin n → LinfSpace D) (m : ℕ) (W_cur : WeightedGraph (Fin m))
      (_ : W_cur.graph.IsTree) (g : Fin n → Fin m) (r : Fin m),
      D ≤ 4 * (2 ^ (step + 1) - 1) ∧
      (∀ x y : Fin n, dist (f x) (f y) ≤ vertexDist W.graph W.weight x y) ∧
      (∀ x y : Fin n, vertexDist W_cur.graph W_cur.weight (g x) (g y) ≤
        vertexDist W.graph W.weight x y) ∧
      (∀ x y : Fin n, dist (f x) (f y) = vertexDist W.graph W.weight x y ∨
        vertexDist W_cur.graph W_cur.weight (g x) (g y) = vertexDist W.graph W.weight x y) ∧
      (∀ k : Fin n, k.val + 1 ≤ 2 ^ (2 ^ step) → g k = r) ∧
      (∀ s ≤ step, ∀ k : Fin n, k.val + 1 ≤ 2 ^ (2 ^ s) →
        ∀ i : Fin D, 4 * (2 ^ (s + 1) - 1) ≤ i.val → f k i = 0) := by
  classical
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr hT.connected.nonempty |> fun h ↦ by
    rwa [Fintype.card_fin] at h
  have hD_bound_step : ∀ {c s : ℕ}, 1 ≤ c → c ≤ 2 ^ (2 ^ s) →
      ⌊(2 / Real.logb 2 (3 / 2)) * Real.logb 2 (c : ℝ)⌋₊ ≤ 4 * 2 ^ s := by
    intro c s hc1 hcub
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
    have hle_r : (c : ℝ) ≤ (2 : ℝ) ^ (2 ^ s : ℕ) := by exact_mod_cast hcub
    have hlog : Real.logb 2 (c : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hc_pos hle_r
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    have hlog_nn : 0 ≤ Real.logb 2 (c : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hc1)
    have ha_lt4 : 2 / Real.logb 2 (3 / 2) < 4 := tree_const_bounds.2
    have hprod : (2 / Real.logb 2 (3 / 2)) * Real.logb 2 (c : ℝ) ≤ ((4 * 2 ^ s : ℕ) : ℝ) := by
      have hcast : ((4 * 2 ^ s : ℕ) : ℝ) = 4 * ((2 ^ s : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      nlinarith
    exact Nat.floor_le_of_le hprod
  induction step with
  | zero =>
      let S₀ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val + 1 ≤ 2 ^ (2 ^ 0)
      have hS₀_ne : S₀.Nonempty :=
        ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num⟩⟩
      have hS₀_card : S₀.card ≤ 2 ^ (2 ^ 0) := by
        have hsub : S₀.image Fin.val ⊆ Finset.range (2 ^ (2 ^ 0)) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
          have := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_range]; omega
        rw [← Finset.card_image_of_injective S₀ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans (by simp)
      obtain ⟨D, f, m, W_cur, hT_cur, g, hD_ub, hf_lip, hg_lip, hpres, r, hr⟩ :=
        lem_terminal_tree_fin S₀.card W hT S₀ hS₀_ne le_rfl
      have hD_le : D ≤ 4 * (2 ^ (0 + 1) - 1) :=
        hD_ub.trans (hD_bound_step hS₀_ne.card_pos hS₀_card)
      refine ⟨D, f, m, W_cur, hT_cur, g, r, hD_le, hf_lip, hg_lip, hpres, ?_, ?_⟩
      · intro k hk; exact hr k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      · intro s hs k _ i hi
        have hs0 : s = 0 := by omega
        subst hs0; omega
  | succ step ih =>
      obtain ⟨D, f, m, W_cur, hT_cur, g, r, hD_le, hf_lip, hg_lip, hpres, hg_r, hprio⟩ := ih
      let S_next : Finset (Fin n) :=
        Finset.univ.filter fun k : Fin n ↦ k.val + 1 ≤ 2 ^ (2 ^ (step + 1))
      let K_next : Finset (Fin m) := S_next.image g
      have hS_ne : S_next.Nonempty := by
        refine ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact Nat.one_le_two_pow
      have hK_ne : K_next.Nonempty := hS_ne.image g
      have hK_card : K_next.card ≤ 2 ^ (2 ^ (step + 1)) := by
        have hsub : S_next.image Fin.val ⊆ Finset.range (2 ^ (2 ^ (step + 1))) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
          have := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_range]; omega
        have hS_ub : S_next.card ≤ 2 ^ (2 ^ (step + 1)) := by
          rw [← Finset.card_image_of_injective S_next Fin.val_injective]
          exact (Finset.card_le_card hsub).trans (by simp)
        exact Finset.card_image_le.trans hS_ub
      obtain ⟨D', f', m', W_next, hT_next, g', hD'_ub, hf'_lip, hg'_lip, hpres', r', hr'⟩ :=
        lem_terminal_tree_fin K_next.card W_cur hT_cur K_next hK_ne le_rfl
      have hD'_le : D' ≤ 4 * 2 ^ (step + 1) :=
        hD'_ub.trans (hD_bound_step hK_ne.card_pos hK_card)
      -- Translate `f'` so `f' r = 0`.
      let f'_shift (z : Fin m) : LinfSpace D' := f' z - f' r
      let f_new (x : Fin n) : LinfSpace (D + D') := linfAppend (f x) (f'_shift (g x))
      let g_new (x : Fin n) : Fin m' := g' (g x)
      have hf_new_lip : ∀ x y : Fin n,
          dist (f_new x) (f_new y) ≤ vertexDist W.graph W.weight x y := fun x y ↦ by
        dsimp only [f_new, f'_shift]
        rw [dist_linfAppend, dist_sub_right]
        exact max_le (hf_lip x y) ((hf'_lip (g x) (g y)).trans (hg_lip x y))
      have hg_new_lip : ∀ x y : Fin n,
          vertexDist W_next.graph W_next.weight (g_new x) (g_new y) ≤
            vertexDist W.graph W.weight x y := fun x y ↦
        (hg'_lip (g x) (g y)).trans (hg_lip x y)
      have hD_tot : D + D' ≤ 4 * (2 ^ (step + 1 + 1) - 1) := by
        have h1 : 1 ≤ 2 ^ (step + 1) := Nat.one_le_two_pow
        have h2 : 2 ^ (step + 1 + 1) = 2 ^ (step + 1) + 2 ^ (step + 1) := by ring
        omega
      refine ⟨D + D', f_new, m', W_next, hT_next, g_new, r', hD_tot, hf_new_lip, hg_new_lip, ?_,
        ?_, ?_⟩
      · intro x y
        rcases hpres x y with h1 | h2
        · left
          refine le_antisymm (hf_new_lip x y) ?_
          dsimp only [f_new]; rw [dist_linfAppend, h1]; exact le_max_left _ _
        · rcases hpres' (g x) (g y) with h3 | h4
          · left
            refine le_antisymm (hf_new_lip x y) ?_
            dsimp only [f_new, f'_shift]
            rw [dist_linfAppend, dist_sub_right, h3, h2]
            exact le_max_right _ _
          · right; exact h4.trans h2
      · intro k hk
        exact hr' (g k) (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
      · intro s hs k hk i hi
        by_cases htop : s = step + 1
        · subst htop; omega
        · have hs_le : s ≤ step := by omega
          dsimp only [f_new, linfAppend]
          by_cases hiD : i.val < D
          · simp only [hiD, ↓reduceDIte]
            exact hprio s hs_le k hk ⟨i.val, hiD⟩ hi
          · simp only [hiD, ↓reduceDIte]
            have hpow_le : 2 ^ (2 ^ s) ≤ 2 ^ (2 ^ step) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hs_le)
            have hgk : g k = r := hg_r k (hk.trans hpow_le)
            simp [f'_shift, hgk]

/-- **Theorem 4.2 (`thm:TreePriorLinfty`, finite-dimensional `LinfSpace D`)**: Given any finite
weighted tree `W : SimpleGraph.WeightedGraph V` (`W.graph.IsTree`) and any priority ordering
`π : Fin (Fintype.card V) ≃ V`, there exist `D : ℕ` and an isometric embedding `f : V → LinfSpace D`
with prioritized dimension `β(j) = 16 * (⌈Real.logb 2 j⌉₊ + 1) = O(log j)`. -/
theorem thm_tree_priority_linfty {V : Type*} [Fintype V]
    (W : WeightedGraph V) (hT : W.graph.IsTree) (π : Fin (Fintype.card V) ≃ V) :
    ∃ (D : ℕ) (f : V → LinfSpace D),
      (∀ x y : V, dist (f x) (f y) = vertexDist W.graph W.weight x y) ∧
      HasPrioritizedDim f π (fun j ↦ 16 * (⌈Real.logb 2 (j : ℝ)⌉₊ + 1)) := by
  classical
  let n : ℕ := Fintype.card V
  let W₀ := weightedGraphEquiv W π.symm
  have hT₀ := weightedGraphEquiv_isTree W hT π.symm
  let L : ℕ := Nat.clog 2 (Nat.clog 2 n)
  have h2L : n ≤ 2 ^ (2 ^ L) := by
    rcases le_or_gt n 2 with hle2 | hgt2
    · have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ L) := Nat.pow_le_pow_right (by norm_num) h1
      omega
    · have h1 : n ≤ 2 ^ (Nat.clog 2 n) := Nat.le_pow_clog (by norm_num) n
      have h2 : Nat.clog 2 n ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) (Nat.clog 2 n)
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  obtain ⟨D, f₀, m, W_cur, _, g, r, _, _, _, hpres, hg_r, hprio⟩ :=
    tree_priority_iter W₀ hT₀ L
  have hf₀_iso : ∀ u v : Fin n, dist (f₀ u) (f₀ v) = vertexDist W₀.graph W₀.weight u v := by
    intro u v
    rcases hpres u v with h1 | h2
    · exact h1
    · have hgu : g u = r := hg_r u (by omega)
      have hgv : g v = r := hg_r v (by omega)
      rw [hgu, hgv, vertexDist_self (fun _ _ h ↦ W_cur.weight_nonneg h)] at h2
      have h0 : u = v := (vertexDist_eq_zero_iff (fun _ _ h ↦ W₀.weight_pos h)
        (W₀.connected u v)).mp h2.symm
      subst h0
      rw [_root_.dist_self, vertexDist_self (fun _ _ h ↦ W₀.weight_nonneg h)]
  refine ⟨D, f₀ ∘ π.symm, ?_, ?_⟩
  · intro x y
    simp only [Function.comp_apply, hf₀_iso, W₀, weightedGraphEquiv_vertexDist W hT π.symm]
  · rw [hasPrioritizedDim_iff]
    intro k i hi
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    let j : ℕ := k.val + 1
    let r_log : ℕ := Nat.clog 2 j
    let s : ℕ := Nat.clog 2 r_log
    have hs_le_L : s ≤ L :=
      Nat.clog_mono_right 2 (Nat.clog_mono_right 2 (by omega : j ≤ n))
    have hj_le_pow : j ≤ 2 ^ (2 ^ s) := by
      rcases le_or_gt j 2 with hle2 | hgt2
      · have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ s) := Nat.pow_le_pow_right (by norm_num) h1
        omega
      · exact (Nat.le_pow_clog (by norm_num) j).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_pow_clog (by norm_num) r_log))
    have hpow_bound : 4 * (2 ^ (s + 1) - 1) ≤ 16 * (r_log + 1) := by
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · rw [hs0]; omega
      · have hlt : 2 ^ (s - 1) < r_log := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
        obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hspos)
        have h2s : 2 ^ (s + 1) = 4 * 2 ^ (s - 1) := by
          rw [hs']
          simp [pow_succ]
          ring
        omega
    have hr_le_ceil : r_log ≤ ⌈Real.logb 2 (k.val + 1 : ℕ)⌉₊ :=
      nat_clog_two_le_ceil_logb (k.val + 1) (Nat.succ_pos k.val)
    exact hprio s hs_le_L k hj_le_pow i (by omega)

/-- **Theorem 4.2 (`thm:TreePriorLinfty`, sequence space `LinfSeq`)**: sequence-space version of
`thm_tree_priority_linfty`. -/
theorem thm_tree_priority_linfty_seq {V : Type*} [Fintype V]
    (W : WeightedGraph V) (hT : W.graph.IsTree) (π : Fin (Fintype.card V) ≃ V) :
    ∃ f : V → LinfSeq,
      (∀ x y : V, dist (f x) (f y) = vertexDist W.graph W.weight x y) ∧
      HasPrioritizedDimLp f π (fun j ↦ 16 * (⌈Real.logb 2 (j : ℝ)⌉₊ + 1)) := by
  obtain ⟨D, f, hiso, hdim⟩ := thm_tree_priority_linfty W hT π
  exact ⟨fun x ↦ linfSpaceToSeq (f x),
    fun x y ↦ (dist_linfSpaceToSeq (f x) (f y)).trans (hiso x y), hdim.toLp⟩

end

end Papers.arxiv_1907_06857
