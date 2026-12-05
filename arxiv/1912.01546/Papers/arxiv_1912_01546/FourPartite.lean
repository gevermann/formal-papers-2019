module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen R. Davtyan, Gevorg M. Minasyan,
   Petros A. Petrosyan, "On the deficiency of complete multipartite graphs", arXiv:1912.01546v1,
   https://arxiv.org/abs/1912.01546v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_01546.Defs
public import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteBipartite
public import PaperLib.Combinatorics.IntervalEdgeColoring.Deficiency

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deficiency Upper Bound for Complete 4-Partite Graphs `K_{l, m, n, l + m + n}`

This module formalizes Section 3 (Theorem 3.8) of Davtyan--Minasyan--Petrosyan (*On the
deficiency of complete multipartite graphs*, `arXiv:1912.01546v1`), proving that for all positive
integers `l, m, n`,
`def(K_{l, m, n, l + m + n}) ≤ min {l ^ 2, m ^ 2, n ^ 2}`,
using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_01546.theorem_3_8`: Theorem 3.8 of `arXiv:1912.01546v1`, decomposing
  `K_{l, m, n, l + m + n}` (after reducing to `l ≤ m ≤ n`) into `H₁ ≅ K_{l, m, n}` and
  `H₂ ≅ K_{l + m + n, l + m + n}`, coloring `H₁` with `l ^ 2` deficiency and continuous upper
  spectral edge `Q₁`, realizing `Q₂ = Q₁ + 1` as the lower spectral edge of an interval coloring
  `β` of `H₂` via Tepanyan--Petrosyan's prescribed-LSE lemma (Lemma 2.1), and matching vertex
  spectra to glue `α` and `β`.
-/

public section

namespace Papers.arxiv_1912_01546

open Finset SimpleGraph

/-! ### Part-size coordinate lemmas and vertex-partition equivalence -/

section VertexHelpers

private lemma tripartiteSizes_zero (l m n : ℕ) : tripartiteSizes l m n 0 = l := by
  rw [tripartiteSizes_def]
  rfl

private lemma tripartiteSizes_one (l m n : ℕ) : tripartiteSizes l m n 1 = m := by
  rw [tripartiteSizes_def]
  rfl

private lemma tripartiteSizes_two (l m n : ℕ) : tripartiteSizes l m n 2 = n := by
  rw [tripartiteSizes_def]
  rfl

private lemma fourPartiteSizes_three (l m n k : ℕ) : fourPartiteSizes l m n k 3 = k := by
  rw [fourPartiteSizes_def]
  rfl

private lemma fourPartiteSizes_castSucc (l m n k : ℕ) (i : Fin 3) :
    fourPartiteSizes l m n k i.castSucc = tripartiteSizes l m n i := by
  fin_cases i <;> rw [fourPartiteSizes_def, tripartiteSizes_def] <;> rfl

private lemma sigma_fin_ext {ι : Type*} {f : ι → ℕ} {u v : Σ i : ι, Fin (f i)}
    (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1) : u = v := by
  rcases u with ⟨i, x⟩
  rcases v with ⟨j, y⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk i) (Fin.ext h2)

private lemma tripartite_fin_val_lt {l m n : ℕ} {i : Fin 3}
    (p : Fin (tripartiteSizes l m n i)) :
    p.1 < (if i.1 = 0 then l else if i.1 = 1 then m else n) := by
  fin_cases i
  · simpa using lt_of_lt_of_eq p.isLt (tripartiteSizes_zero l m n)
  · simpa using lt_of_lt_of_eq p.isLt (tripartiteSizes_one l m n)
  · simpa using lt_of_lt_of_eq p.isLt (tripartiteSizes_two l m n)

private def fourPartiteVertexEquiv (l m n : ℕ) :
    (Σ i : Fin 4, Fin (fourPartiteSizes l m n (l + m + n) i)) ≃
      (Σ i : Fin 3, Fin (tripartiteSizes l m n i)) ⊕ Fin (l + m + n) where
  toFun v :=
    if h : v.1.1 < 3 then
      Sum.inl ⟨⟨v.1.1, h⟩,
        Fin.cast (fourPartiteSizes_castSucc l m n (l + m + n) ⟨v.1.1, h⟩) v.2⟩
    else
      Sum.inr (Fin.cast (by
        have h3 : v.1 = 3 := Fin.ext (by have := v.1.isLt; omega)
        rw [h3, fourPartiteSizes_three]) v.2)
  invFun
    | Sum.inl z =>
      ⟨z.1.castSucc, Fin.cast (fourPartiteSizes_castSucc l m n (l + m + n) z.1).symm z.2⟩
    | Sum.inr t =>
      ⟨3, Fin.cast (fourPartiteSizes_three l m n (l + m + n)).symm t⟩
  left_inv v := by
    dsimp only
    split_ifs with h
    · exact sigma_fin_ext (Fin.ext rfl) rfl
    · exact sigma_fin_ext (Fin.ext (by dsimp only; have := v.1.isLt; omega)) rfl
  right_inv x := by
    rcases x with z | t
    · dsimp only
      split_ifs with h
      · exact congrArg Sum.inl (sigma_fin_ext (Fin.ext rfl) rfl)
      · exact absurd z.1.isLt h
    · dsimp only
      split_ifs with h
      · exfalso; revert h; decide
      · exact congrArg Sum.inr (Fin.ext rfl)

private lemma fourPartiteVertexEquiv_fst_inl {l m n : ℕ}
    {v : Σ i : Fin 4, Fin (fourPartiteSizes l m n (l + m + n) i)}
    {z : Σ i : Fin 3, Fin (tripartiteSizes l m n i)}
    (h : fourPartiteVertexEquiv l m n v = Sum.inl z) :
    v.1 = z.1.castSucc := by
  have hsym := ((fourPartiteVertexEquiv l m n).eq_symm_apply).mpr h
  rw [hsym]
  rfl

private lemma fourPartiteVertexEquiv_fst_inr {l m n : ℕ}
    {v : Σ i : Fin 4, Fin (fourPartiteSizes l m n (l + m + n) i)}
    {t : Fin (l + m + n)}
    (h : fourPartiteVertexEquiv l m n v = Sum.inr t) :
    v.1 = 3 := by
  have hsym := ((fourPartiteVertexEquiv l m n).eq_symm_apply).mpr h
  rw [hsym]
  rfl

private lemma fourPartiteVertexEquiv_symm_inl {l m n : ℕ}
    (z : Σ i : Fin 3, Fin (tripartiteSizes l m n i)) :
    fourPartiteVertexEquiv l m n ((fourPartiteVertexEquiv l m n).symm (Sum.inl z)) = Sum.inl z :=
  (fourPartiteVertexEquiv l m n).apply_symm_apply (Sum.inl z)

private lemma fourPartiteVertexEquiv_symm_inr {l m n : ℕ} (t : Fin (l + m + n)) :
    fourPartiteVertexEquiv l m n ((fourPartiteVertexEquiv l m n).symm (Sum.inr t)) = Sum.inr t :=
  (fourPartiteVertexEquiv l m n).apply_symm_apply (Sum.inr t)

end VertexHelpers

/-! ### Coloring `α` of `H₁ ≅ K_{l, m, n}` and its upper spectral edge `Q₁` -/

section TripartiteSubcoloring

private def fourPartiteH1Color (l m n : ℕ)
    (x y : Σ i : Fin 3, Fin (tripartiteSizes l m n i)) : ℕ :=
  match x.1.1, y.1.1 with
  | 0, 2 => x.2.1 + y.2.1 + 1
  | 2, 0 => y.2.1 + x.2.1 + 1
  | 1, 2 => l + x.2.1 + y.2.1 + 1
  | 2, 1 => l + y.2.1 + x.2.1 + 1
  | 1, 0 => l + n + x.2.1 + y.2.1 + 1
  | 0, 1 => l + n + y.2.1 + x.2.1 + 1
  | _, _ => 0

private lemma fourPartiteH1Color_symm (l m n : ℕ)
    (x y : Σ i : Fin 3, Fin (tripartiteSizes l m n i)) :
    fourPartiteH1Color l m n y x = fourPartiteH1Color l m n x y := by
  rcases x with ⟨ix, px⟩
  rcases y with ⟨iy, py⟩
  fin_cases ix <;> fin_cases iy <;> rfl

private def fourPartiteH1Labeling (l m n : ℕ) :
    (completeMultipartiteGraphFin (tripartiteSizes l m n)).EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun x y _ ↦ fourPartiteH1Color l m n x y)
    (fun x y _ ↦ fourPartiteH1Color_symm l m n x y)

private lemma isProperEdgeColoring_fourPartiteH1Labeling (l m n : ℕ) :
    (completeMultipartiteGraphFin (tripartiteSizes l m n)).IsProperEdgeColoring
      (fourPartiteH1Labeling l m n) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ heq
  rcases v with ⟨iv, pv⟩
  rcases w₁ with ⟨i₁, p₁⟩
  rcases w₂ with ⟨i₂, p₂⟩
  rw [completeMultipartiteGraphFin_adj] at h₁ h₂
  change fourPartiteH1Color l m n ⟨iv, pv⟩ ⟨i₁, p₁⟩ =
    fourPartiteH1Color l m n ⟨iv, pv⟩ ⟨i₂, p₂⟩ at heq
  have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 := by fin_cases iv <;> simp
  have hi1 : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 := by fin_cases i₁ <;> simp
  have hi2 : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 := by fin_cases i₂ <;> simp
  rcases hiv with rfl | rfl | rfl <;>
    rcases hi1 with rfl | rfl | rfl <;>
    rcases hi2 with rfl | rfl | rfl
  all_goals
    try exact absurd rfl h₁
  all_goals
    try exact absurd rfl h₂
  all_goals
    simp [fourPartiteH1Color] at heq
  all_goals
    try exact sigma_fin_ext rfl (by omega)
  all_goals
    try have := lt_of_lt_of_eq p₁.isLt (tripartiteSizes_zero l m n)
    try have := lt_of_lt_of_eq p₁.isLt (tripartiteSizes_one l m n)
    try have := lt_of_lt_of_eq p₁.isLt (tripartiteSizes_two l m n)
    try have := lt_of_lt_of_eq p₂.isLt (tripartiteSizes_zero l m n)
    try have := lt_of_lt_of_eq p₂.isLt (tripartiteSizes_one l m n)
    try have := lt_of_lt_of_eq p₂.isLt (tripartiteSizes_two l m n)
    omega

private lemma sSup_Icc_eq {a b : ℕ} (hab : a ≤ b) : sSup (Set.Icc a b) = b :=
  le_antisymm
    (csSup_le (Set.nonempty_Icc.mpr hab) fun _ hx ↦ hx.2)
    (le_csSup (Set.finite_Icc a b).bddAbove (Set.right_mem_Icc.mpr hab))

private lemma sSup_Icc_union_Icc_eq {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hbd : b ≤ d) :
    sSup (Set.Icc a b ∪ Set.Icc c d) = d :=
  le_antisymm
    (csSup_le ((Set.nonempty_Icc.mpr hab).mono Set.subset_union_left) fun _ hx ↦ by
      rcases hx with hx1 | hx2
      · exact hx1.2.trans hbd
      · exact hx2.2)
    (le_csSup ((Set.finite_Icc a b).union (Set.finite_Icc c d)).bddAbove
      (Or.inr (Set.right_mem_Icc.mpr hcd)))

private lemma incidentColorSet_h1_two (l m n : ℕ) (j : Fin (tripartiteSizes l m n 2)) :
    (fourPartiteH1Labeling l m n).incidentColorSet ⟨2, j⟩ =
      Set.Icc (j.1 + 1) (j.1 + l + m) := by
  ext a
  rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨⟨iw, pw⟩, hw, rfl⟩
    rw [completeMultipartiteGraphFin_adj] at hw
    have hiw : iw.1 < 3 := iw.isLt
    have hne : (2 : ℕ) ≠ iw.1 := fun h ↦ hw (Fin.ext h)
    have hpw := tripartite_fin_val_lt pw
    rcases (by omega : iw.1 = 0 ∨ iw.1 = 1) with hw0 | hw1
    · have hi0 : iw = 0 := Fin.ext hw0
      subst hi0
      simp only [Fin.val_zero, ↓reduceIte] at hpw
      change j.1 + 1 ≤ pw.1 + j.1 + 1 ∧ pw.1 + j.1 + 1 ≤ j.1 + l + m
      omega
    · have hi1 : iw = 1 := Fin.ext hw1
      subst hi1
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at hpw
      change j.1 + 1 ≤ l + pw.1 + j.1 + 1 ∧ l + pw.1 + j.1 + 1 ≤ j.1 + l + m
      omega
  · rintro ⟨ha1, ha2⟩
    by_cases hal : a ≤ j.1 + l
    · refine ⟨⟨0, ⟨a - (j.1 + 1), ?_⟩⟩, ?_, ?_⟩
      · rw [tripartiteSizes_zero]
        omega
      · rw [completeMultipartiteGraphFin_adj]; dsimp only; decide
      · change (a - (j.1 + 1)) + j.1 + 1 = a
        omega
    · refine ⟨⟨1, ⟨a - (j.1 + l + 1), ?_⟩⟩, ?_, ?_⟩
      · rw [tripartiteSizes_one]
        omega
      · rw [completeMultipartiteGraphFin_adj]; dsimp only; decide
      · change l + (a - (j.1 + l + 1)) + j.1 + 1 = a
        omega

private lemma incidentColorSet_h1_one (l m n : ℕ) (i : Fin (tripartiteSizes l m n 1)) :
    (fourPartiteH1Labeling l m n).incidentColorSet ⟨1, i⟩ =
      Set.Icc (i.1 + l + 1) (i.1 + 2 * l + n) := by
  ext a
  rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨⟨iw, pw⟩, hw, rfl⟩
    rw [completeMultipartiteGraphFin_adj] at hw
    have hiw : iw.1 < 3 := iw.isLt
    have hne : (1 : ℕ) ≠ iw.1 := fun h ↦ hw (Fin.ext h)
    have hpw := tripartite_fin_val_lt pw
    rcases (by omega : iw.1 = 0 ∨ iw.1 = 2) with hw0 | hw2
    · have hi0 : iw = 0 := Fin.ext hw0
      subst hi0
      simp only [Fin.val_zero, ↓reduceIte] at hpw
      change i.1 + l + 1 ≤ l + n + i.1 + pw.1 + 1 ∧ l + n + i.1 + pw.1 + 1 ≤ i.1 + 2 * l + n
      omega
    · have hi2 : iw = 2 := Fin.ext hw2
      subst hi2
      simp only [Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hpw
      change i.1 + l + 1 ≤ l + i.1 + pw.1 + 1 ∧ l + i.1 + pw.1 + 1 ≤ i.1 + 2 * l + n
      omega
  · rintro ⟨ha1, ha2⟩
    by_cases han : a ≤ i.1 + l + n
    · refine ⟨⟨2, ⟨a - (i.1 + l + 1), ?_⟩⟩, ?_, ?_⟩
      · rw [tripartiteSizes_two]
        omega
      · rw [completeMultipartiteGraphFin_adj]; dsimp only; decide
      · change l + i.1 + (a - (i.1 + l + 1)) + 1 = a
        omega
    · refine ⟨⟨0, ⟨a - (i.1 + l + n + 1), ?_⟩⟩, ?_, ?_⟩
      · rw [tripartiteSizes_zero]
        omega
      · rw [completeMultipartiteGraphFin_adj]; dsimp only; decide
      · change l + n + i.1 + (a - (i.1 + l + n + 1)) + 1 = a
        omega

private lemma incidentColorSet_h1_zero (l m n : ℕ) (p : Fin (tripartiteSizes l m n 0)) :
    (fourPartiteH1Labeling l m n).incidentColorSet ⟨0, p⟩ =
      Set.Icc (p.1 + 1) (p.1 + n) ∪ Set.Icc (p.1 + l + n + 1) (p.1 + l + n + m) := by
  ext a
  rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_union, Set.mem_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨⟨iw, pw⟩, hw, rfl⟩
    rw [completeMultipartiteGraphFin_adj] at hw
    have hiw : iw.1 < 3 := iw.isLt
    have hne : (0 : ℕ) ≠ iw.1 := fun h ↦ hw (Fin.ext h)
    have hpw := tripartite_fin_val_lt pw
    rcases (by omega : iw.1 = 1 ∨ iw.1 = 2) with hw1 | hw2
    · have hi1 : iw = 1 := Fin.ext hw1
      subst hi1
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at hpw
      right
      change p.1 + l + n + 1 ≤ l + n + pw.1 + p.1 + 1 ∧
        l + n + pw.1 + p.1 + 1 ≤ p.1 + l + n + m
      omega
    · have hi2 : iw = 2 := Fin.ext hw2
      subst hi2
      simp only [Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hpw
      left
      change p.1 + 1 ≤ p.1 + pw.1 + 1 ∧ p.1 + pw.1 + 1 ≤ p.1 + n
      omega
  · rintro (⟨ha1, ha2⟩ | ⟨ha1, ha2⟩)
    · refine ⟨⟨2, ⟨a - (p.1 + 1), ?_⟩⟩, ?_, ?_⟩
      · rw [tripartiteSizes_two]
        omega
      · rw [completeMultipartiteGraphFin_adj]; dsimp only; decide
      · change p.1 + (a - (p.1 + 1)) + 1 = a
        omega
    · refine ⟨⟨1, ⟨a - (p.1 + l + n + 1), ?_⟩⟩, ?_, ?_⟩
      · rw [tripartiteSizes_one]
        omega
      · rw [completeMultipartiteGraphFin_adj]; dsimp only; decide
      · change l + n + (a - (p.1 + l + n + 1)) + p.1 + 1 = a
        omega

private lemma maxIncidentColor_h1_two {l m n : ℕ} (hl : 0 < l)
    (j : Fin (tripartiteSizes l m n 2)) :
    (fourPartiteH1Labeling l m n).maxIncidentColor ⟨2, j⟩ = j.1 + l + m := by
  rw [EdgeLabeling.maxIncidentColor_def, incidentColorSet_h1_two]
  exact sSup_Icc_eq (by omega)

private lemma maxIncidentColor_h1_one {l m n : ℕ} (hl : 0 < l)
    (i : Fin (tripartiteSizes l m n 1)) :
    (fourPartiteH1Labeling l m n).maxIncidentColor ⟨1, i⟩ = i.1 + 2 * l + n := by
  rw [EdgeLabeling.maxIncidentColor_def, incidentColorSet_h1_one]
  exact sSup_Icc_eq (by omega)

private lemma maxIncidentColor_h1_zero {l m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : Fin (tripartiteSizes l m n 0)) :
    (fourPartiteH1Labeling l m n).maxIncidentColor ⟨0, p⟩ = p.1 + l + n + m := by
  rw [EdgeLabeling.maxIncidentColor_def, incidentColorSet_h1_zero]
  exact sSup_Icc_union_Icc_eq (by omega) (by omega) (by omega)

private lemma vertexDeficiency_h1_two (l m n : ℕ) (j : Fin (tripartiteSizes l m n 2)) :
    (fourPartiteH1Labeling l m n).vertexDeficiency ⟨2, j⟩ = 0 := by
  rw [EdgeLabeling.vertexDeficiency_def, incidentColorSet_h1_two, setDeficiency_Icc]

private lemma vertexDeficiency_h1_one (l m n : ℕ) (i : Fin (tripartiteSizes l m n 1)) :
    (fourPartiteH1Labeling l m n).vertexDeficiency ⟨1, i⟩ = 0 := by
  rw [EdgeLabeling.vertexDeficiency_def, incidentColorSet_h1_one, setDeficiency_Icc]

private lemma vertexDeficiency_h1_zero {l m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (p : Fin (tripartiteSizes l m n 0)) :
    (fourPartiteH1Labeling l m n).vertexDeficiency ⟨0, p⟩ = l := by
  rw [EdgeLabeling.vertexDeficiency_def, incidentColorSet_h1_zero,
    setDeficiency_Icc_union_Icc (by omega) (by omega) (by omega)]
  omega

private lemma coloringDeficiency_h1 {l m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (fourPartiteH1Labeling l m n).coloringDeficiency = l ^ 2 := by
  rw [EdgeLabeling.coloringDeficiency_def, Fintype.sum_sigma, Fin.sum_univ_three]
  have h0 : ∑ p : Fin (tripartiteSizes l m n 0),
      (fourPartiteH1Labeling l m n).vertexDeficiency ⟨0, p⟩ = l ^ 2 := by
    calc
      ∑ p : Fin (tripartiteSizes l m n 0),
          (fourPartiteH1Labeling l m n).vertexDeficiency ⟨0, p⟩
        = ∑ _p : Fin (tripartiteSizes l m n 0), l :=
            Finset.sum_congr rfl fun p _ ↦ vertexDeficiency_h1_zero hm hn p
      _ = tripartiteSizes l m n 0 * l := by simp
      _ = l ^ 2 := by rw [tripartiteSizes_zero]; ring
  have h1 : ∑ i : Fin (tripartiteSizes l m n 1),
      (fourPartiteH1Labeling l m n).vertexDeficiency ⟨1, i⟩ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ vertexDeficiency_h1_one l m n i
  have h2 : ∑ j : Fin (tripartiteSizes l m n 2),
      (fourPartiteH1Labeling l m n).vertexDeficiency ⟨2, j⟩ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ vertexDeficiency_h1_two l m n j
  rw [h0, h1, h2, add_zero, add_zero]

private lemma isContinuousSeq_upperSpectralEdge_h1 {l m n : ℕ}
    (hl : 0 < l) (hm : 0 < m) (hmn : m ≤ n) :
    ((fourPartiteH1Labeling l m n).upperSpectralEdge Finset.univ).IsContinuousSeq := by
  have hn : 0 < n := hm.trans_le hmn
  set Q₁ := (fourPartiteH1Labeling l m n).upperSpectralEdge Finset.univ
  have hlen : Q₁.length = l + m + n := by
    rw [EdgeLabeling.length_upperSpectralEdge, Finset.card_univ,
      card_completeMultipartiteGraphFin, Fin.sum_univ_three, tripartiteSizes_zero,
      tripartiteSizes_one, tripartiteSizes_two]
  have hne : Q₁ ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have hbound : ∀ z : Σ i : Fin 3, Fin (tripartiteSizes l m n i),
      l + m ≤ (fourPartiteH1Labeling l m n).maxIncidentColor z ∧
      (fourPartiteH1Labeling l m n).maxIncidentColor z ≤ 2 * l + m + n - 1 := by
    rintro ⟨i, x⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · have hx := lt_of_lt_of_eq x.isLt (tripartiteSizes_zero l m n)
      rw [maxIncidentColor_h1_zero hm hn x]
      omega
    · have hx := lt_of_lt_of_eq x.isLt (tripartiteSizes_one l m n)
      rw [maxIncidentColor_h1_one hl x]
      omega
    · have hx := lt_of_lt_of_eq x.isLt (tripartiteSizes_two l m n)
      rw [maxIncidentColor_h1_two hl x]
      omega
  have hmin_ge : l + m ≤ Q₁.seqMin := by
    obtain ⟨z, _, hz⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp (List.seqMin_mem hne)
    rw [← hz]
    exact (hbound z).1
  have hmax_le : Q₁.seqMax ≤ 2 * l + m + n - 1 := by
    obtain ⟨z, _, hz⟩ := EdgeLabeling.mem_upperSpectralEdge_iff.mp (List.seqMax_mem hne)
    rw [← hz]
    exact (hbound z).2
  refine ⟨hne, (fourPartiteH1Labeling l m n).pairwise_le_upperSpectralEdge Finset.univ, ?_⟩
  intro x hx1 hx2
  have hx_lo : l + m ≤ x := hmin_ge.trans hx1
  have hx_hi : x ≤ 2 * l + m + n - 1 := hx2.trans hmax_le
  rw [EdgeLabeling.mem_upperSpectralEdge_iff]
  by_cases hx_mid : x < l + m + n
  · refine ⟨⟨2, ⟨x - (l + m), by rw [tripartiteSizes_two]; omega⟩⟩, Finset.mem_univ _, ?_⟩
    rw [maxIncidentColor_h1_two hl]
    change x - (l + m) + l + m = x
    omega
  · refine ⟨⟨0, ⟨x - (l + m + n), by rw [tripartiteSizes_zero]; omega⟩⟩, Finset.mem_univ _, ?_⟩
    rw [maxIncidentColor_h1_zero hm hn]
    change x - (l + m + n) + l + n + m = x
    omega

end TripartiteSubcoloring

/-! ### Gluing `α` and `β₀` into `K_{l, m, n, l + m + n}` -/

section GluingColoring

private noncomputable def fourPartiteColor {l m n : ℕ}
    (α : (completeMultipartiteGraphFin (tripartiteSizes l m n)).EdgeLabeling ℕ)
    (β₀ : (completeBipartiteGraph (Σ i : Fin 3, Fin (tripartiteSizes l m n i))
      (Fin (l + m + n))).EdgeLabeling ℕ)
    (σ : Equiv.Perm (Σ i : Fin 3, Fin (tripartiteSizes l m n i)))
    (x y : (Σ i : Fin 3, Fin (tripartiteSizes l m n i)) ⊕ Fin (l + m + n)) : ℕ :=
  match x, y with
  | Sum.inl z₁, Sum.inl z₂ =>
    if h : z₁.1 ≠ z₂.1 then α.get z₁ z₂ h else 0
  | Sum.inl z, Sum.inr t =>
    β₀.get (Sum.inl (σ z)) (Sum.inr t) (by simp)
  | Sum.inr t, Sum.inl z =>
    β₀.get (Sum.inr t) (Sum.inl (σ z)) (by simp)
  | Sum.inr _, Sum.inr _ => 0

private lemma fourPartiteColor_inl_inl {l m n : ℕ}
    (α : (completeMultipartiteGraphFin (tripartiteSizes l m n)).EdgeLabeling ℕ)
    (β₀ : (completeBipartiteGraph (Σ i : Fin 3, Fin (tripartiteSizes l m n i))
      (Fin (l + m + n))).EdgeLabeling ℕ)
    (σ : Equiv.Perm (Σ i : Fin 3, Fin (tripartiteSizes l m n i)))
    {z₁ z₂ : Σ i : Fin 3, Fin (tripartiteSizes l m n i)}
    (h : (completeMultipartiteGraphFin (tripartiteSizes l m n)).Adj z₁ z₂) :
    fourPartiteColor α β₀ σ (Sum.inl z₁) (Sum.inl z₂) = α.get z₁ z₂ h := by
  dsimp only [fourPartiteColor]
  split_ifs with h'
  · rfl
  · exact absurd h h'

private lemma fourPartiteColor_symm {l m n : ℕ}
    (α : (completeMultipartiteGraphFin (tripartiteSizes l m n)).EdgeLabeling ℕ)
    (β₀ : (completeBipartiteGraph (Σ i : Fin 3, Fin (tripartiteSizes l m n i))
      (Fin (l + m + n))).EdgeLabeling ℕ)
    (σ : Equiv.Perm (Σ i : Fin 3, Fin (tripartiteSizes l m n i)))
    (x y : (Σ i : Fin 3, Fin (tripartiteSizes l m n i)) ⊕ Fin (l + m + n)) :
    fourPartiteColor α β₀ σ y x = fourPartiteColor α β₀ σ x y := by
  rcases x with z₁ | t₁ <;> rcases y with z₂ | t₂
  · dsimp only [fourPartiteColor]
    split_ifs with h1 h2 h2
    · exact EdgeLabeling.get_comm z₁ z₂ h1
    · exact absurd (Ne.symm h1) h2
    · exact absurd (Ne.symm h2) h1
    · rfl
  · exact EdgeLabeling.get_comm (Sum.inl (σ z₁)) (Sum.inr t₂) (by simp)
  · exact EdgeLabeling.get_comm (Sum.inr t₁) (Sum.inl (σ z₂)) (by simp)
  · rfl

private lemma theorem_3_8_ordered {l m n : ℕ} (hl : 0 < l) (hlm : l ≤ m) (hmn : m ≤ n) :
    (completeMultipartiteGraphFin (fourPartiteSizes l m n (l + m + n))).deficiency ≤ l ^ 2 := by
  classical
  have hm : 0 < m := hl.trans_le hlm
  have hn : 0 < n := hm.trans_le hmn
  let V₁ := Σ i : Fin 3, Fin (tripartiteSizes l m n i)
  let H₁ := completeMultipartiteGraphFin (tripartiteSizes l m n)
  let α := fourPartiteH1Labeling l m n
  have hα_prop : H₁.IsProperEdgeColoring α := isProperEdgeColoring_fourPartiteH1Labeling l m n
  have hα_inc_fin : ∀ z : V₁, (α.incidentColorSet z).Finite :=
    fun z ↦ α.finite_incidentColorSet z
  have hα_inc_ne : ∀ z : V₁, (α.incidentColorSet z).Nonempty := by
    intro z
    rw [EdgeLabeling.incidentColorSet_nonempty_iff]
    rintro h
    rcases z with ⟨i, x⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · exact h ⟨1, ⟨0, by rw [tripartiteSizes_one]; exact hm⟩⟩
        (by rw [completeMultipartiteGraphFin_adj]; dsimp only; decide)
    · exact h ⟨0, ⟨0, by rw [tripartiteSizes_zero]; exact hl⟩⟩
        (by rw [completeMultipartiteGraphFin_adj]; dsimp only; decide)
    · exact h ⟨0, ⟨0, by rw [tripartiteSizes_zero]; exact hl⟩⟩
        (by rw [completeMultipartiteGraphFin_adj]; dsimp only; decide)
  let Q₁ : List ℕ := α.upperSpectralEdge Finset.univ
  have hQ₁ : Q₁.IsContinuousSeq := isContinuousSeq_upperSpectralEdge_h1 hl hm hmn
  let Q₂ : List ℕ := Q₁.seqShift 1
  have hQ₂ : Q₂.IsContinuousSeq := hQ₁.seqShift 1
  have hQ₂_len : Q₂.length = l + m + n := by
    rw [List.length_seqShift, EdgeLabeling.length_upperSpectralEdge, Finset.card_univ,
      card_completeMultipartiteGraphFin, Fin.sum_univ_three, tripartiteSizes_zero,
      tripartiteSizes_one, tripartiteSizes_two]
  have hU_card : Fintype.card V₁ = Q₂.length := by
    rw [hQ₂_len, card_completeMultipartiteGraphFin, Fin.sum_univ_three, tripartiteSizes_zero,
      tripartiteSizes_one, tripartiteSizes_two]
  have hV_card : Fintype.card (Fin (l + m + n)) = Q₂.length := by
    rw [hQ₂_len, Fintype.card_fin]
  obtain ⟨β₀, hβ₀_int, hβ₀_lse_inl, _⟩ :=
    exists_isIntervalEdgeColoring_completeBipartiteGraph_lse_eq hU_card hV_card hQ₂
  have hmap_alpha :
      (Finset.univ : Finset V₁).val.map (fun z ↦ α.maxIncidentColor z + 1) =
        (Q₂ : Multiset ℕ) := by
    have hq1 : (Q₁ : Multiset ℕ) = (Finset.univ : Finset V₁).val.map α.maxIncidentColor := by
      change ((α.upperSpectralEdge Finset.univ : List ℕ) : Multiset ℕ) = _
      rw [EdgeLabeling.upperSpectralEdge_def, Multiset.sort_eq]
    rw [show Q₂ = Q₁.map (· + 1) from List.seqShift_def Q₁ 1, ← Multiset.map_coe, hq1,
      Multiset.map_map, Function.comp_def]
  have hmap_beta :
      (Finset.univ : Finset V₁).val.map (fun z ↦ β₀.minIncidentColor (Sum.inl z)) =
        (Q₂ : Multiset ℕ) := by
    rw [← hβ₀_lse_inl, EdgeLabeling.lowerSpectralEdge_def, Multiset.sort_eq,
      Finset.map_val, Multiset.map_map, Function.comp_def]
    rfl
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq (hmap_alpha.trans hmap_beta.symm)
  have hβ₀_inc_inl : ∀ z : V₁,
      β₀.incidentColorSet (Sum.inl (σ z)) =
        Set.Icc (α.maxIncidentColor z + 1) (α.maxIncidentColor z + (l + m + n)) := by
    intro z
    have : Nonempty (Fin (l + m + n)) := ⟨⟨0, by omega⟩⟩
    have hnotiso : ¬ (completeBipartiteGraph V₁ (Fin (l + m + n))).IsIsolated (Sum.inl (σ z)) :=
      not_isIsolated_completeBipartiteGraph_inl (σ z)
    have hIcc := hβ₀_int.incidentColorSet_eq_Icc hnotiso
    have hspan := hβ₀_int.maxIncidentColor_add_one_eq hnotiso
    have hdeg : (completeBipartiteGraph V₁ (Fin (l + m + n))).degree (Sum.inl (σ z)) =
        l + m + n := by
      have heq : (completeBipartiteGraph V₁ (Fin (l + m + n))).neighborFinset (Sum.inl (σ z)) =
          Finset.univ.map Function.Embedding.inr := by
        ext y
        cases y <;> simp
      rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    have hmin : β₀.minIncidentColor (Sum.inl (σ z)) = α.maxIncidentColor z + 1 := hσ z
    have hmax : β₀.maxIncidentColor (Sum.inl (σ z)) = α.maxIncidentColor z + (l + m + n) := by
      rw [hdeg, hmin] at hspan
      omega
    rw [hIcc, hmin, hmax]
  let G := completeMultipartiteGraphFin (fourPartiteSizes l m n (l + m + n))
  let e := fourPartiteVertexEquiv l m n
  let γ : G.EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v _ ↦ fourPartiteColor α β₀ σ (e u) (e v))
    (fun u v _ ↦ fourPartiteColor_symm α β₀ σ (e u) (e v))
  have hγ_prop : G.IsProperEdgeColoring γ := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro u w₁ w₂ h₁ h₂ heq
    change fourPartiteColor α β₀ σ (e u) (e w₁) = fourPartiteColor α β₀ σ (e u) (e w₂) at heq
    rcases hu : e u with z | t <;> rcases hw1 : e w₁ with z₁ | t₁ <;>
      rcases hw2 : e w₂ with z₂ | t₂ <;> rw [hu, hw1, hw2] at heq
    · have hadj1 : H₁.Adj z z₁ := by
        rw [completeMultipartiteGraphFin_adj] at h₁ ⊢
        rw [fourPartiteVertexEquiv_fst_inl hu, fourPartiteVertexEquiv_fst_inl hw1] at h₁
        exact fun hc ↦ h₁ (congrArg Fin.castSucc hc)
      have hadj2 : H₁.Adj z z₂ := by
        rw [completeMultipartiteGraphFin_adj] at h₂ ⊢
        rw [fourPartiteVertexEquiv_fst_inl hu, fourPartiteVertexEquiv_fst_inl hw2] at h₂
        exact fun hc ↦ h₂ (congrArg Fin.castSucc hc)
      rw [fourPartiteColor_inl_inl α β₀ σ hadj1, fourPartiteColor_inl_inl α β₀ σ hadj2] at heq
      have hz := (isProperEdgeColoring_iff_forall_adj.mp hα_prop) z z₁ z₂ hadj1 hadj2 heq
      apply e.injective
      rw [hw1, hw2, hz]
    · have hadj1 : H₁.Adj z z₁ := by
        rw [completeMultipartiteGraphFin_adj] at h₁ ⊢
        rw [fourPartiteVertexEquiv_fst_inl hu, fourPartiteVertexEquiv_fst_inl hw1] at h₁
        exact fun hc ↦ h₁ (congrArg Fin.castSucc hc)
      rw [fourPartiteColor_inl_inl α β₀ σ hadj1] at heq
      dsimp only [fourPartiteColor] at heq
      have hle : α.get z z₁ hadj1 ≤ α.maxIncidentColor z :=
        α.le_maxIncidentColor_of_adj hadj1 (hα_inc_fin z)
      have hmem : β₀.get (Sum.inl (σ z)) (Sum.inr t₂) (by simp) ∈
          β₀.incidentColorSet (Sum.inl (σ z)) :=
        β₀.mem_incidentColorSet_of_adj (by simp)
      rw [hβ₀_inc_inl z, Set.mem_Icc] at hmem
      omega
    · have hadj2 : H₁.Adj z z₂ := by
        rw [completeMultipartiteGraphFin_adj] at h₂ ⊢
        rw [fourPartiteVertexEquiv_fst_inl hu, fourPartiteVertexEquiv_fst_inl hw2] at h₂
        exact fun hc ↦ h₂ (congrArg Fin.castSucc hc)
      rw [fourPartiteColor_inl_inl α β₀ σ hadj2] at heq
      dsimp only [fourPartiteColor] at heq
      have hle : α.get z z₂ hadj2 ≤ α.maxIncidentColor z :=
        α.le_maxIncidentColor_of_adj hadj2 (hα_inc_fin z)
      have hmem : β₀.get (Sum.inl (σ z)) (Sum.inr t₁) (by simp) ∈
          β₀.incidentColorSet (Sum.inl (σ z)) :=
        β₀.mem_incidentColorSet_of_adj (by simp)
      rw [hβ₀_inc_inl z, Set.mem_Icc] at hmem
      omega
    · dsimp only [fourPartiteColor] at heq
      have ht := Sum.inr.inj ((isProperEdgeColoring_iff_forall_adj.mp
        hβ₀_int.isProperEdgeColoring) (Sum.inl (σ z)) (Sum.inr t₁) (Sum.inr t₂)
        (by simp) (by simp) heq)
      apply e.injective
      rw [hw1, hw2, ht]
    · dsimp only [fourPartiteColor] at heq
      have hz := σ.injective (Sum.inl.inj
        ((isProperEdgeColoring_iff_forall_adj.mp hβ₀_int.isProperEdgeColoring)
          (Sum.inr t) (Sum.inl (σ z₁)) (Sum.inl (σ z₂)) (by simp) (by simp) heq))
      apply e.injective
      rw [hw1, hw2, hz]
    · exfalso
      rw [completeMultipartiteGraphFin_adj, fourPartiteVertexEquiv_fst_inr hu,
        fourPartiteVertexEquiv_fst_inr hw2] at h₂
      exact h₂ rfl
    · exfalso
      rw [completeMultipartiteGraphFin_adj, fourPartiteVertexEquiv_fst_inr hu,
        fourPartiteVertexEquiv_fst_inr hw1] at h₁
      exact h₁ rfl
    · exfalso
      rw [completeMultipartiteGraphFin_adj, fourPartiteVertexEquiv_fst_inr hu,
        fourPartiteVertexEquiv_fst_inr hw1] at h₁
      exact h₁ rfl
  have hγ_inc_inr : ∀ t : Fin (l + m + n),
      γ.incidentColorSet (e.symm (Sum.inr t)) = β₀.incidentColorSet (Sum.inr t) := by
    intro t
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw_eq : e w with z | t'
      · refine ⟨Sum.inl (σ z), by simp, ?_⟩
        change β₀.get (Sum.inr t) (Sum.inl (σ z)) _ =
          fourPartiteColor α β₀ σ (e (e.symm (Sum.inr t))) (e w)
        rw [fourPartiteVertexEquiv_symm_inr, hw_eq]
        rfl
      · exfalso
        rw [completeMultipartiteGraphFin_adj,
          fourPartiteVertexEquiv_fst_inr (fourPartiteVertexEquiv_symm_inr t),
          fourPartiteVertexEquiv_fst_inr hw_eq] at hw
        exact hw rfl
    · rintro ⟨x, hx, rfl⟩
      rcases x with z' | t'
      · refine ⟨e.symm (Sum.inl (σ.symm z')), ?_, ?_⟩
        · rw [completeMultipartiteGraphFin_adj,
            fourPartiteVertexEquiv_fst_inr (fourPartiteVertexEquiv_symm_inr t),
            fourPartiteVertexEquiv_fst_inl (fourPartiteVertexEquiv_symm_inl (σ.symm z'))]
          intro hc
          have hval : (3 : ℕ) = (σ.symm z').1.1 := congrArg Fin.val hc
          have hlt := (σ.symm z').1.isLt
          omega
        · change fourPartiteColor α β₀ σ (e (e.symm (Sum.inr t)))
            (e (e.symm (Sum.inl (σ.symm z')))) = β₀.get (Sum.inr t) (Sum.inl z') hx
          rw [fourPartiteVertexEquiv_symm_inr, fourPartiteVertexEquiv_symm_inl]
          dsimp only [fourPartiteColor]
          simp only [Equiv.apply_symm_apply]
      · simp at hx
  have hγ_inc_inl : ∀ z : V₁,
      γ.incidentColorSet (e.symm (Sum.inl z)) =
        α.incidentColorSet z ∪ β₀.incidentColorSet (Sum.inl (σ z)) := by
    intro z
    ext c
    simp only [Set.mem_union, EdgeLabeling.mem_incidentColorSet_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw_eq : e w with z' | t
      · have hadj : H₁.Adj z z' := by
          rw [completeMultipartiteGraphFin_adj,
            fourPartiteVertexEquiv_fst_inl (fourPartiteVertexEquiv_symm_inl z),
            fourPartiteVertexEquiv_fst_inl hw_eq] at hw
          exact fun hc ↦ hw (congrArg Fin.castSucc hc)
        left
        refine ⟨z', hadj, ?_⟩
        change α.get z z' hadj =
          fourPartiteColor α β₀ σ (e (e.symm (Sum.inl z))) (e w)
        rw [fourPartiteVertexEquiv_symm_inl, hw_eq, fourPartiteColor_inl_inl α β₀ σ hadj]
      · right
        refine ⟨Sum.inr t, by simp, ?_⟩
        change β₀.get (Sum.inl (σ z)) (Sum.inr t) _ =
          fourPartiteColor α β₀ σ (e (e.symm (Sum.inl z))) (e w)
        rw [fourPartiteVertexEquiv_symm_inl, hw_eq]
        rfl
    · rintro (⟨z', hz', rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨e.symm (Sum.inl z'), ?_, ?_⟩
        · rw [completeMultipartiteGraphFin_adj,
            fourPartiteVertexEquiv_fst_inl (fourPartiteVertexEquiv_symm_inl z),
            fourPartiteVertexEquiv_fst_inl (fourPartiteVertexEquiv_symm_inl z')]
          intro hc
          have hval : z.1.castSucc.1 = z'.1.castSucc.1 := congrArg Fin.val hc
          exact hz' (Fin.ext hval)
        · change fourPartiteColor α β₀ σ (e (e.symm (Sum.inl z)))
            (e (e.symm (Sum.inl z'))) = α.get z z' hz'
          rw [fourPartiteVertexEquiv_symm_inl, fourPartiteVertexEquiv_symm_inl,
            fourPartiteColor_inl_inl α β₀ σ hz']
      · rcases x with z' | t
        · simp at hx
        · refine ⟨e.symm (Sum.inr t), ?_, ?_⟩
          · rw [completeMultipartiteGraphFin_adj,
              fourPartiteVertexEquiv_fst_inl (fourPartiteVertexEquiv_symm_inl z),
              fourPartiteVertexEquiv_fst_inr (fourPartiteVertexEquiv_symm_inr t)]
            intro hc
            have hval : z.1.1 = (3 : ℕ) := congrArg Fin.val hc
            have hlt := z.1.isLt
            omega
          · change fourPartiteColor α β₀ σ (e (e.symm (Sum.inl z)))
              (e (e.symm (Sum.inr t))) = β₀.get (Sum.inl (σ z)) (Sum.inr t) hx
            rw [fourPartiteVertexEquiv_symm_inl, fourPartiteVertexEquiv_symm_inr]
            rfl
  have hγ_def_inr : ∀ t : Fin (l + m + n), γ.vertexDeficiency (e.symm (Sum.inr t)) = 0 := by
    intro t
    rw [γ.vertexDeficiency_eq_zero_iff, hγ_inc_inr t]
    exact hβ₀_int.ordConnected_incidentColorSet (Sum.inr t)
  have hγ_def_inl : ∀ z : V₁, γ.vertexDeficiency (e.symm (Sum.inl z)) = α.vertexDeficiency z := by
    intro z
    rw [EdgeLabeling.vertexDeficiency_def, EdgeLabeling.vertexDeficiency_def,
      hγ_inc_inl z, hβ₀_inc_inl z, EdgeLabeling.maxIncidentColor_def]
    exact setDeficiency_union_Icc_above (hα_inc_ne z) (hα_inc_fin z) (by omega)
  have hγ_col_def : γ.coloringDeficiency = l ^ 2 := by
    rw [EdgeLabeling.coloringDeficiency_def,
      Fintype.sum_equiv e _ (fun x ↦ γ.vertexDeficiency (e.symm x)) (fun _ ↦ by simp),
      Fintype.sum_sum_type]
    have hs1 : ∑ z : V₁, γ.vertexDeficiency (e.symm (Sum.inl z)) = α.coloringDeficiency := by
      rw [EdgeLabeling.coloringDeficiency_def]
      exact Finset.sum_congr rfl fun z _ ↦ hγ_def_inl z
    have hs2 : ∑ t : Fin (l + m + n), γ.vertexDeficiency (e.symm (Sum.inr t)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hγ_def_inr t
    rw [hs1, hs2, add_zero]
    exact coloringDeficiency_h1 hm hn
  exact hγ_col_def ▸ deficiency_le_coloringDeficiency hγ_prop

end GluingColoring

/-! ### Unordered reduction and Theorem 3.8 -/

section Theorem38

private lemma deficiency_fourPartiteSizes_swap01 (l m n k : ℕ) :
    (completeMultipartiteGraphFin (fourPartiteSizes l m n k)).deficiency =
      (completeMultipartiteGraphFin (fourPartiteSizes m l n k)).deficiency := by
  have h : fourPartiteSizes l m n k ∘ Equiv.swap (0 : Fin 4) 1 = fourPartiteSizes m l n k := by
    ext i
    fin_cases i <;> simp [fourPartiteSizes_def, Equiv.swap_apply_def]
  rw [← h]
  exact (deficiency_completeMultipartiteGraphFin_perm (fourPartiteSizes l m n k)
    (Equiv.swap (0 : Fin 4) 1)).symm

private lemma deficiency_fourPartiteSizes_swap12 (l m n k : ℕ) :
    (completeMultipartiteGraphFin (fourPartiteSizes l m n k)).deficiency =
      (completeMultipartiteGraphFin (fourPartiteSizes l n m k)).deficiency := by
  have h : fourPartiteSizes l m n k ∘ Equiv.swap (1 : Fin 4) 2 = fourPartiteSizes l n m k := by
    ext i
    fin_cases i <;> simp [fourPartiteSizes_def, Equiv.swap_apply_def]
  rw [← h]
  exact (deficiency_completeMultipartiteGraphFin_perm (fourPartiteSizes l m n k)
    (Equiv.swap (1 : Fin 4) 2)).symm

private lemma deficiency_fourPartiteSizes_swap02 (l m n k : ℕ) :
    (completeMultipartiteGraphFin (fourPartiteSizes l m n k)).deficiency =
      (completeMultipartiteGraphFin (fourPartiteSizes n m l k)).deficiency := by
  have h : fourPartiteSizes l m n k ∘ Equiv.swap (0 : Fin 4) 2 = fourPartiteSizes n m l k := by
    ext i
    fin_cases i <;> simp [fourPartiteSizes_def, Equiv.swap_apply_def]
  rw [← h]
  exact (deficiency_completeMultipartiteGraphFin_perm (fourPartiteSizes l m n k)
    (Equiv.swap (0 : Fin 4) 2)).symm

private lemma sq_le_min_three {a b c x : ℕ} (h1 : x ≤ a) (h2 : x ≤ b) (h3 : x ≤ c) :
    x ^ 2 ≤ min (a ^ 2) (min (b ^ 2) (c ^ 2)) :=
  le_min (Nat.pow_le_pow_left h1 2)
    (le_min (Nat.pow_le_pow_left h2 2) (Nat.pow_le_pow_left h3 2))

/-- For any positive integers `l, m, n`, the deficiency of the complete 4-partite graph
`K_{l, m, n, l + m + n}` satisfies
`def(K_{l, m, n, l + m + n}) ≤ min {l ^ 2, m ^ 2, n ^ 2}`. -/
theorem theorem_3_8 {l m n : ℕ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    (completeMultipartiteGraphFin (fourPartiteSizes l m n (l + m + n))).deficiency ≤
      min (l ^ 2) (min (m ^ 2) (n ^ 2)) := by
  rcases le_total l m with hlm | hml
  · rcases le_total m n with hmn | hnm
    · exact (theorem_3_8_ordered hl hlm hmn).trans (sq_le_min_three le_rfl hlm (hlm.trans hmn))
    · rcases le_total l n with hln | hnl
      · rw [deficiency_fourPartiteSizes_swap12, show l + m + n = l + n + m by omega]
        exact (theorem_3_8_ordered hl hln hnm).trans (sq_le_min_three le_rfl hlm hln)
      · rw [deficiency_fourPartiteSizes_swap12, deficiency_fourPartiteSizes_swap01,
          show l + m + n = n + l + m by omega]
        exact (theorem_3_8_ordered hn hnl hlm).trans (sq_le_min_three hnl (hnl.trans hlm) le_rfl)
  · rcases le_total l n with hln | hnl
    · rw [deficiency_fourPartiteSizes_swap01, show l + m + n = m + l + n by omega]
      exact (theorem_3_8_ordered hm hml hln).trans (sq_le_min_three hml le_rfl (hml.trans hln))
    · rcases le_total m n with hmn | hnm
      · rw [deficiency_fourPartiteSizes_swap01, deficiency_fourPartiteSizes_swap12,
          show l + m + n = m + n + l by omega]
        exact (theorem_3_8_ordered hm hmn hnl).trans (sq_le_min_three hml le_rfl hmn)
      · rw [deficiency_fourPartiteSizes_swap02, show l + m + n = n + m + l by omega]
        exact (theorem_3_8_ordered hn hnm hml).trans (sq_le_min_three (hnm.trans hml) hnm le_rfl)

end Theorem38

end Papers.arxiv_1912_01546
