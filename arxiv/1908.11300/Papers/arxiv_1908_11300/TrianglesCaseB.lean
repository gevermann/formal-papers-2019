module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Christophe Picouleau, "On
   graceful difference labelings of disjoint unions of circuits", arXiv:1908.11300,
   https://arxiv.org/abs/1908.11300v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Combinatorics.Digraph.Copy
public import Papers.arxiv_1908_11300.TrianglesCaseA

/-!
# Inductive Triangle Labelings: Case B and Lemma 8 Cases A & B

This module formalizes **Case B** (`n = 2θ + t`, `θ = 3t + 1`, `t ≥ 2`) of Lemma 7
(`Gracefull2019.tex`, lines 541–612, Tables 3–4) and the Case A/B `\overrightarrow{C_4}` insertion
step of Lemma 8 (`Gracefull2019.tex`, lines 834–839):
1. `caseBBaseLabel`: Table 3 vertex labeling on `T_1, …, T_{2θ}`, differing from `caseABaseLabel`
   only by permuting the 6 vertex labels of `T_{2θ-1}, T_{2θ}` (`caseBBaseLabel_bijOn`).
2. `caseBFlip` and `caseB_exists_bounded_labeling`: paired triangle conflict resolution on
   `\pi_2, …, \pi_{\theta-1}` combined with flipping `\pi_0, \pi_1` via `caseABFlip01 θ t (θ - 1)`.
3. `caseAB_insertC4_gdl`, `caseA_exists_c4_labeling`, `caseB_exists_c4_labeling`: replacing `T_2` by
   `\overrightarrow{C_4}` with new vertex label `1` and shifting all existing labels by `+1` yields
   a graceful difference labeling for `\overrightarrow{C_4} + (n - 1)\overrightarrow{C_3}`.
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

open Function

section CaseBVertexLabeling

/-- Table 3 (`Gracefull2019.tex`, lines 550–571) vertex labeling for Case B (`n = 2θ + t`,
`θ = 3t + 1`), differing from `caseABaseLabel` only on `T_{2θ-1}` (`j = 2θ - 2`) and `T_{2θ}`
(`j = 2θ - 1`). -/
def caseBBaseLabel (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) (p : Fin (2 * θ + t) × Fin 3) : ℤ :=
  let j := p.1.1
  let a := p.2
  if j = 2 * θ - 2 then
    match a with
    | 0 => 2 * (θ : ℤ) - 1
    | 1 => 3 * (θ : ℤ) + 3 * (t : ℤ) + 1
    | 2 => 4 * (θ : ℤ) + 3 * (t : ℤ) + 1
  else if j = 2 * θ - 1 then
    match a with
    | 0 => 2 * (θ : ℤ)
    | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) + 2
    | 2 => 3 * (θ : ℤ)
  else
    caseABaseLabel θ t f' p

private def caseABSwapFun (θ t : ℕ) (hθ : 4 ≤ θ) (p : Fin (2 * θ + t) × Fin 3) :
    Fin (2 * θ + t) × Fin 3 :=
  if p.1.1 = 2 * θ - 2 then
    match p.2 with
    | 0 => p
    | 1 => (⟨2 * θ - 1, by omega⟩, 2)
    | 2 => (⟨2 * θ - 1, by omega⟩, 1)
  else if p.1.1 = 2 * θ - 1 then
    match p.2 with
    | 0 => p
    | 1 => (⟨2 * θ - 2, by omega⟩, 2)
    | 2 => (⟨2 * θ - 2, by omega⟩, 1)
  else p

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, h⟩ <;> simp at h <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨_ | _ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

private lemma fin6_cases (x : Fin 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨_ | _ | _ | _ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · omega

private lemma caseABSwap_invol (θ t : ℕ) (hθ : 4 ≤ θ) (p : Fin (2 * θ + t) × Fin 3) :
    caseABSwapFun θ t hθ (caseABSwapFun θ t hθ p) = p := by
  rcases p with ⟨⟨j, hj⟩, a⟩
  dsimp [caseABSwapFun]
  by_cases h1 : j = 2 * θ - 2
  · subst h1
    have hne : 2 * θ - 1 ≠ 2 * θ - 2 := by omega
    rcases fin3_cases a with rfl | rfl | rfl <;> simp [hne]
  · by_cases h2 : j = 2 * θ - 1
    · subst h2
      rcases fin3_cases a with rfl | rfl | rfl <;> simp [h1]
    · simp [h1, h2]

private def caseABSwapPerm (θ t : ℕ) (hθ : 4 ≤ θ) :
    (Fin (2 * θ + t) × Fin 3) ≃ (Fin (2 * θ + t) × Fin 3) where
  toFun := caseABSwapFun θ t hθ
  invFun := caseABSwapFun θ t hθ
  left_inv := caseABSwap_invol θ t hθ
  right_inv := caseABSwap_invol θ t hθ

theorem caseBBaseLabel_bijOn {θ t : ℕ} (hθ : 4 ≤ θ) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hbij' : Set.BijOn f' Set.univ (Set.Icc 1 (Fintype.card (Fin t × Fin 3) : ℤ))) :
    Set.BijOn (caseBBaseLabel θ t f') Set.univ
      (Set.Icc 1 (Fintype.card (Fin (2 * θ + t) × Fin 3) : ℤ)) := by
  have heq : caseBBaseLabel θ t f' = caseABaseLabel θ t f' ∘ caseABSwapPerm θ t hθ := by
    ext ⟨⟨j, hj⟩, a⟩
    dsimp only [Function.comp, caseABSwapPerm, Equiv.coe_fn_mk, caseABSwapFun]
    have hjlt1 : 2 * θ - 2 < 2 * θ := by omega
    have hjlt2 : 2 * θ - 1 < 2 * θ := by omega
    have heven1 : (2 * θ - 2) % 2 = 0 := by omega
    have hodd2 : (2 * θ - 1) % 2 = 1 := by omega
    have hdiv1 : (2 * θ - 2) / 2 = θ - 1 := by omega
    have hdiv2 : (2 * θ - 1) / 2 = θ - 1 := by omega
    by_cases h1 : j = 2 * θ - 2
    · subst h1
      rcases fin3_cases a with rfl | rfl | rfl <;>
        simp [caseBBaseLabel, caseABaseLabel_def, hjlt1, hjlt2, hodd2, hdiv2] <;>
        omega
    · by_cases h2 : j = 2 * θ - 1
      · subst h2
        rcases fin3_cases a with rfl | rfl | rfl <;>
          simp [caseBBaseLabel, caseABaseLabel_def, h1, hjlt1, hjlt2, heven1, hdiv1] <;>
          omega
      · simp [caseBBaseLabel, h1, h2]
  rw [heq]
  exact (caseABaseLabel_bijOn hθ ht hbij').comp (caseABSwapPerm θ t hθ).bijective.bijOn_univ

end CaseBVertexLabeling

section CaseBDifferenceLabels

private theorem triArcDiff_caseB_top_first {θ t : ℕ} (hθ : 4 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseBBaseLabel θ t f' (⟨2 * θ - 2, by omega⟩, c)) a =
      match a with
      | 0 => (θ : ℤ) + 3 * (t : ℤ) + 2
      | 1 => (θ : ℤ)
      | 2 => -(2 * (θ : ℤ) + 3 * (t : ℤ) + 2) := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp only [triArcDiff_def] <;> dsimp [caseBBaseLabel] <;>
    rw [ite_eq_left rfl, ite_eq_left rfl] <;> omega

private theorem triArcDiff_caseB_top_second {θ t : ℕ} (hθ : 4 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseBBaseLabel θ t f' (⟨2 * θ - 1, by omega⟩, c)) a =
      match a with
      | 0 => 2 * (θ : ℤ) + 3 * (t : ℤ) + 2
      | 1 => -((θ : ℤ) + 3 * (t : ℤ) + 2)
      | 2 => -(θ : ℤ) := by
  have hne : ¬ (2 * θ - 1 = 2 * θ - 2) := by omega
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp only [triArcDiff_def] <;> dsimp [caseBBaseLabel] <;>
    simp only [hne, ↓reduceIte] <;> omega

private def caseBFlip (θ t : ℕ) (j : Fin (2 * θ + t)) : Bool :=
  if j.1 < 4 then caseABFlip01 θ t (θ - 1)
  else if j.1 < 2 * θ - 2 then pairFlip (2 * θ) ((j.1 + 1) / 2)
  else false

private def caseBBucketValue (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) :
    Sum CaseABBucket (Fin 6) → ℤ
  | .inl (.small01 idx) =>
    let v : ℤ := match idx with
      | 0 => 2 * (θ : ℤ)
      | 1 => -2 * (θ : ℤ)
      | 2 => -(2 * (θ : ℤ) - 1)
      | 3 => 2 * (θ : ℤ) - 1
    if caseABFlip01 θ t (θ - 1) then -v else v
  | .inl (.pairS i side) => signedPairSmall (2 * θ) i side (pairFlip (2 * θ) i)
  | .inl (.med0 idx) =>
    let v : ℤ := match idx with
      | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 4
      | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 2)
    if caseABFlip01 θ t (θ - 1) then -v else v
  | .inl (.med1 side) =>
    let v : ℤ := if side then 4 * (θ : ℤ) + 3 * (t : ℤ) - 5 else -(4 * (θ : ℤ) + 3 * (t : ℤ) - 3)
    if caseABFlip01 θ t (θ - 1) then -v else v
  | .inl (.pairM i side) => signedPairMed (2 * θ) (6 * θ + 3 * t + 1) i side (pairFlip (2 * θ) i)
  | .inl (.big01 idx) =>
    let v : ℤ := match idx with
      | 0 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 4)
      | 1 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
      | 2 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
      | 3 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 6)
    if caseABFlip01 θ t (θ - 1) then -v else v
  | .inl (.pairB i side) => signedPairBig (6 * θ + 3 * t + 1) i side (pairFlip (2 * θ) i)
  | .inl (.tail m a) =>
    if hm : m < t then triArcDiff (fun c ↦ f' (⟨m, hm⟩, c)) a else 0
  | .inr k =>
    match k with
    | 0 => (θ : ℤ) + 3 * (t : ℤ) + 2
    | 1 => (θ : ℤ)
    | 2 => -(2 * (θ : ℤ) + 3 * (t : ℤ) + 2)
    | 3 => 2 * (θ : ℤ) + 3 * (t : ℤ) + 2
    | 4 => -((θ : ℤ) + 3 * (t : ℤ) + 2)
    | 5 => -(θ : ℤ)

private def swap02 (a : Fin 3) : Fin 3 :=
  match a with | 0 => 2 | 1 => 1 | 2 => 0

private lemma swap02_inj {a₁ a₂ : Fin 3} (h : swap02 a₁ = swap02 a₂) : a₁ = a₂ := by
  fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | cases h

private def rawCaseBArcBucket (θ t : ℕ) (j : Fin (2 * θ + t)) (a : Fin 3) :
    Sum CaseABBucket (Fin 6) :=
  if j.1 = 0 then
    .inl (match a with | 0 => .small01 0 | 1 => .med0 0 | 2 => .big01 0)
  else if j.1 = 1 then
    .inl (match a with | 0 => .big01 1 | 1 => .small01 1 | 2 => .med0 1)
  else if j.1 = 2 then
    .inl (match a with | 0 => .big01 2 | 1 => .med1 false | 2 => .small01 2)
  else if j.1 = 3 then
    .inl (match a with | 0 => .med1 true | 1 => .small01 3 | 2 => .big01 3)
  else if j.1 < 2 * θ - 2 then
    let i := (j.1 + 1) / 2
    if j.1 % 2 = 1 then
      .inl (match a with | 0 => .pairB i false | 1 => .pairS i false | 2 => .pairM i false)
    else
      .inl (match a with | 0 => .pairS i true | 1 => .pairM i true | 2 => .pairB i true)
  else if j.1 = 2 * θ - 2 then
    .inr (match a with | 0 => 0 | 1 => 1 | 2 => 2)
  else if j.1 = 2 * θ - 1 then
    .inr (match a with | 0 => 3 | 1 => 4 | 2 => 5)
  else
    .inl (.tail (j.1 - 2 * θ) a)

private def caseBArcBucket (θ t : ℕ) (j : Fin (2 * θ + t)) (a : Fin 3) :
    Sum CaseABBucket (Fin 6) :=
  rawCaseBArcBucket θ t j (if caseBFlip θ t j then swap02 a else a)

private def caseBBucketOk (θ t : ℕ) : Sum CaseABBucket (Fin 6) → Prop
  | .inl (.pairS i side) =>
      2 ≤ i ∧ i ≤ θ - 1 ∧ (side = true → i < θ - 1) ∧ (side = false → 3 ≤ i)
  | .inl (.pairM i side) =>
      2 ≤ i ∧ i ≤ θ - 1 ∧ (side = true → i < θ - 1) ∧ (side = false → 3 ≤ i)
  | .inl (.pairB i side) =>
      2 ≤ i ∧ i ≤ θ - 1 ∧ (side = true → i < θ - 1) ∧ (side = false → 3 ≤ i)
  | .inl (.tail m _) => m < t
  | _ => True

private theorem caseBArcBucket_valid {θ t : ℕ} (hθ : 7 ≤ θ) (ht : 2 ≤ t)
    (j : Fin (2 * θ + t)) (a : Fin 3) :
    caseBBucketOk θ t (caseBArcBucket θ t j a) := by
  rcases j with ⟨j, hj⟩
  dsimp [caseBArcBucket, rawCaseBArcBucket, caseBBucketOk]
  by_cases h0 : j = 0
  · rw [ite_eq_left h0]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases caseBFlip θ t ⟨j, hj⟩ <;> trivial
  · rw [ite_eq_right h0]
    by_cases h1 : j = 1
    · rw [ite_eq_left h1]
      rcases fin3_cases a with rfl | rfl | rfl <;> cases caseBFlip θ t ⟨j, hj⟩ <;> trivial
    · rw [ite_eq_right h1]
      by_cases h2 : j = 2
      · rw [ite_eq_left h2]
        rcases fin3_cases a with rfl | rfl | rfl <;> cases caseBFlip θ t ⟨j, hj⟩ <;> trivial
      · rw [ite_eq_right h2]
        by_cases h3 : j = 3
        · rw [ite_eq_left h3]
          rcases fin3_cases a with rfl | rfl | rfl <;> cases caseBFlip θ t ⟨j, hj⟩ <;> trivial
        · rw [ite_eq_right h3]
          by_cases hlo : j < 2 * θ - 2
          · rw [ite_eq_left hlo]
            by_cases hodd : j % 2 = 1
            · rw [ite_eq_left hodd]
              rcases fin3_cases a with rfl | rfl | rfl <;> cases caseBFlip θ t ⟨j, hj⟩ <;>
                exact ⟨by omega, by omega, (fun hs ↦ by cases hs), fun _ ↦ by omega⟩
            · rw [ite_eq_right hodd]
              rcases fin3_cases a with rfl | rfl | rfl <;> cases caseBFlip θ t ⟨j, hj⟩ <;>
                exact ⟨by omega, by omega, (fun _ ↦ by omega), fun hs ↦ by cases hs⟩
          · rw [ite_eq_right hlo]
            by_cases ht1 : j = 2 * θ - 2
            · rw [ite_eq_left ht1]
              rcases fin3_cases a with rfl | rfl | rfl <;> cases caseBFlip θ t ⟨j, hj⟩ <;> trivial
            · rw [ite_eq_right ht1]
              by_cases ht2 : j = 2 * θ - 1
              · rw [ite_eq_left ht2]
                rcases fin3_cases a with rfl | rfl | rfl <;> cases caseBFlip θ t ⟨j, hj⟩ <;>
                  trivial
              · rw [ite_eq_right ht2]
                rcases fin3_cases a with rfl | rfl | rfl <;> cases caseBFlip θ t ⟨j, hj⟩ <;>
                  dsimp [swap02] <;> omega

private def caseBBucketTriangle (θ : ℕ) : Sum CaseABBucket (Fin 6) → ℕ
  | .inl b => caseABucketTriangle θ b
  | .inr k => if k.1 < 3 then 2 * θ - 2 else 2 * θ - 1

private theorem caseBBucketTriangle_rawCaseBArcBucket {θ t : ℕ} (hθ : 7 ≤ θ)
    (j : Fin (2 * θ + t)) (a : Fin 3) :
    caseBBucketTriangle θ (rawCaseBArcBucket θ t j a) = j.1 := by
  rcases j with ⟨j, hj⟩
  dsimp [rawCaseBArcBucket]
  by_cases h0 : j = 0
  · rw [ite_eq_left h0]; rcases fin3_cases a with rfl | rfl | rfl <;>
      dsimp [caseBBucketTriangle, caseABucketTriangle_def] <;> omega
  · rw [ite_eq_right h0]
    by_cases h1 : j = 1
    · rw [ite_eq_left h1]; rcases fin3_cases a with rfl | rfl | rfl <;>
        dsimp [caseBBucketTriangle, caseABucketTriangle_def] <;> omega
    · rw [ite_eq_right h1]
      by_cases h2 : j = 2
      · rw [ite_eq_left h2]; rcases fin3_cases a with rfl | rfl | rfl <;>
          dsimp [caseBBucketTriangle, caseABucketTriangle_def] <;> omega
      · rw [ite_eq_right h2]
        by_cases h3 : j = 3
        · rw [ite_eq_left h3]; rcases fin3_cases a with rfl | rfl | rfl <;>
            dsimp [caseBBucketTriangle, caseABucketTriangle_def] <;> omega
        · rw [ite_eq_right h3]
          by_cases hlo : j < 2 * θ - 2
          · rw [ite_eq_left hlo]
            by_cases hodd : j % 2 = 1
            · rw [ite_eq_left hodd]; rcases fin3_cases a with rfl | rfl | rfl <;>
                dsimp [caseBBucketTriangle, caseABucketTriangle_def] <;> omega
            · rw [ite_eq_right hodd]; rcases fin3_cases a with rfl | rfl | rfl <;>
                dsimp [caseBBucketTriangle, caseABucketTriangle_def] <;> omega
          · rw [ite_eq_right hlo]
            by_cases ht1 : j = 2 * θ - 2
            · rw [ite_eq_left ht1]; rcases fin3_cases a with rfl | rfl | rfl <;>
                dsimp [caseBBucketTriangle] <;> omega
            · rw [ite_eq_right ht1]
              by_cases ht2 : j = 2 * θ - 1
              · rw [ite_eq_left ht2]; rcases fin3_cases a with rfl | rfl | rfl <;>
                  dsimp [caseBBucketTriangle] <;> omega
              · rw [ite_eq_right ht2]; rcases fin3_cases a with rfl | rfl | rfl <;>
                  dsimp [caseBBucketTriangle, caseABucketTriangle_def] <;> omega

private theorem rawCaseBArcBucket_inj {θ t : ℕ} (hθ : 7 ≤ θ)
    {j₁ j₂ : Fin (2 * θ + t)} {a₁ a₂ : Fin 3}
    (heq : rawCaseBArcBucket θ t j₁ a₁ = rawCaseBArcBucket θ t j₂ a₂) :
    j₁ = j₂ ∧ a₁ = a₂ := by
  have hj : j₁ = j₂ := by
    ext
    calc j₁.1 = caseBBucketTriangle θ (rawCaseBArcBucket θ t j₁ a₁) :=
          (caseBBucketTriangle_rawCaseBArcBucket hθ j₁ a₁).symm
      _ = caseBBucketTriangle θ (rawCaseBArcBucket θ t j₂ a₂) :=
          congrArg (caseBBucketTriangle θ) heq
      _ = j₂.1 := caseBBucketTriangle_rawCaseBArcBucket hθ j₂ a₂
  subst hj
  refine ⟨rfl, ?_⟩
  rcases j₁ with ⟨j, hj⟩
  dsimp [rawCaseBArcBucket] at heq
  by_cases h0 : j = 0
  · simp only [h0, ↓reduceIte] at heq
    rcases fin3_cases a₁ with rfl | rfl | rfl <;>
      rcases fin3_cases a₂ with rfl | rfl | rfl <;>
      simp only [Sum.inl.injEq, reduceCtorEq] at heq <;> rfl
  · simp only [h0, ↓reduceIte] at heq
    by_cases h1 : j = 1
    · simp only [h1, ↓reduceIte] at heq
      rcases fin3_cases a₁ with rfl | rfl | rfl <;>
        rcases fin3_cases a₂ with rfl | rfl | rfl <;>
        simp only [Sum.inl.injEq, reduceCtorEq] at heq <;> rfl
    · simp only [h1, ↓reduceIte] at heq
      by_cases h2 : j = 2
      · simp only [h2, ↓reduceIte] at heq
        rcases fin3_cases a₁ with rfl | rfl | rfl <;>
          rcases fin3_cases a₂ with rfl | rfl | rfl <;>
          simp only [Sum.inl.injEq, reduceCtorEq] at heq <;> rfl
      · simp only [h2, ↓reduceIte] at heq
        by_cases h3 : j = 3
        · simp only [h3, ↓reduceIte] at heq
          rcases fin3_cases a₁ with rfl | rfl | rfl <;>
            rcases fin3_cases a₂ with rfl | rfl | rfl <;>
            simp only [Sum.inl.injEq, reduceCtorEq] at heq <;> rfl
        · simp only [h3, ↓reduceIte] at heq
          by_cases hlo : j < 2 * θ - 2
          · simp only [hlo, ↓reduceIte] at heq
            by_cases hodd : j % 2 = 1
            · simp only [hodd, ↓reduceIte] at heq
              rcases fin3_cases a₁ with rfl | rfl | rfl <;>
                rcases fin3_cases a₂ with rfl | rfl | rfl <;>
                simp only [Sum.inl.injEq, reduceCtorEq] at heq <;> rfl
            · simp only [hodd, ↓reduceIte] at heq
              rcases fin3_cases a₁ with rfl | rfl | rfl <;>
                rcases fin3_cases a₂ with rfl | rfl | rfl <;>
                simp only [Sum.inl.injEq, reduceCtorEq] at heq <;> rfl
          · simp only [hlo, ↓reduceIte] at heq
            by_cases ht1 : j = 2 * θ - 2
            · simp only [ht1, ↓reduceIte] at heq
              rcases fin3_cases a₁ with rfl | rfl | rfl <;>
                rcases fin3_cases a₂ with rfl | rfl | rfl <;>
                simp only [Sum.inr.injEq, Fin.ext_iff] at heq <;>
                first | rfl | omega
            · simp only [ht1, ↓reduceIte] at heq
              by_cases ht2 : j = 2 * θ - 1
              · simp only [ht2, ↓reduceIte] at heq
                rcases fin3_cases a₁ with rfl | rfl | rfl <;>
                  rcases fin3_cases a₂ with rfl | rfl | rfl <;>
                  simp only [Sum.inr.injEq, Fin.ext_iff] at heq <;>
                  first | rfl | omega
              · simp only [ht2, ↓reduceIte] at heq
                rcases fin3_cases a₁ with rfl | rfl | rfl <;>
                  rcases fin3_cases a₂ with rfl | rfl | rfl <;>
                  simp only [Sum.inl.injEq, CaseABBucket.tail.injEq, Fin.ext_iff] at heq <;>
                  first | rfl | omega

private theorem caseBArcBucket_inj {θ t : ℕ} (hθ : 7 ≤ θ)
    {j₁ j₂ : Fin (2 * θ + t)} {a₁ a₂ : Fin 3}
    (heq : caseBArcBucket θ t j₁ a₁ = caseBArcBucket θ t j₂ a₂) :
    j₁ = j₂ ∧ a₁ = a₂ := by
  obtain ⟨rfl, ha⟩ := rawCaseBArcBucket_inj hθ heq
  refine ⟨rfl, ?_⟩
  by_cases hfl : caseBFlip θ t j₁ = true
  · simp only [hfl, ↓reduceIte] at ha; exact swap02_inj ha
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ha; exact ha

private theorem diffLabel_caseB_eq_bucket {θ t : ℕ} (hθ : 7 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    {j : Fin (2 * θ + t)} {a b : Fin 3} (hab : (Digraph.directedCycle 3).Adj a b) :
    diffLabel (applyTriangleFlips (caseBFlip θ t) (caseBBaseLabel θ t f')) (j, a) (j, b) =
      caseBBucketValue θ t f' (caseBArcBucket θ t j a) := by
  have hadj : (Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3)).Adj
      (j, a) (j, b) :=
    (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab⟩)
  rw [applyTriangleFlips_diffLabel _ _ hadj]
  rcases j with ⟨j, hj⟩
  have hbase_eq : j < 2 * θ - 2 →
      (fun c ↦ caseBBaseLabel θ t f' (⟨j, hj⟩, c)) =
        (fun c ↦ caseABaseLabel θ t f' (⟨j, hj⟩, c)) := by
    intro hjlt; ext c; dsimp [caseBBaseLabel]; split_ifs <;> omega
  by_cases h0 : j = 0
  · subst h0
    have hfl : caseBFlip θ t ⟨0, hj⟩ = caseABFlip01 θ t (θ - 1) := by simp [caseBFlip]
    have hd0 := triArcDiff_caseA_zero (θ := θ) (t := t) (by omega) f'
    dsimp [caseBArcBucket]; rw [hfl, hbase_eq (by omega)]
    rcases fin3_cases a with rfl | rfl | rfl <;>
      cases hfl01 : caseABFlip01 θ t (θ - 1) <;>
      simp [rawCaseBArcBucket, swap02, hd0, caseBBucketValue, hfl01]
  · by_cases h1 : j = 1
    · subst h1
      have hfl : caseBFlip θ t ⟨1, hj⟩ = caseABFlip01 θ t (θ - 1) := by simp [caseBFlip]
      have hd1 := triArcDiff_caseA_one (θ := θ) (t := t) (by omega) f'
      dsimp [caseBArcBucket]; rw [hfl, hbase_eq (by omega)]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        cases hfl01 : caseABFlip01 θ t (θ - 1) <;>
        simp [rawCaseBArcBucket, swap02, hd1, caseBBucketValue, hfl01]
    · by_cases h2 : j = 2
      · subst h2
        have hfl : caseBFlip θ t ⟨2, hj⟩ = caseABFlip01 θ t (θ - 1) := by simp [caseBFlip]
        have hd2 := triArcDiff_caseA_two (θ := θ) (t := t) (by omega) f'
        dsimp [caseBArcBucket]; rw [hfl, hbase_eq (by omega)]
        rcases fin3_cases a with rfl | rfl | rfl <;>
          cases hfl01 : caseABFlip01 θ t (θ - 1) <;>
          simp [rawCaseBArcBucket, swap02, hd2, caseBBucketValue, hfl01]
      · by_cases h3 : j = 3
        · subst h3
          have hfl : caseBFlip θ t ⟨3, hj⟩ = caseABFlip01 θ t (θ - 1) := by simp [caseBFlip]
          have hd3 := triArcDiff_caseA_three (θ := θ) (t := t) (by omega) f'
          dsimp [caseBArcBucket]; rw [hfl, hbase_eq (by omega)]
          rcases fin3_cases a with rfl | rfl | rfl <;>
            cases hfl01 : caseABFlip01 θ t (θ - 1) <;>
            simp [rawCaseBArcBucket, swap02, hd3, caseBBucketValue, hfl01]
        · by_cases hj_lo : j < 2 * θ - 2
          · have hfl : caseBFlip θ t ⟨j, hj⟩ = pairFlip (2 * θ) ((j + 1) / 2) := by
              dsimp [caseBFlip]; rw [ite_eq_right (by omega), ite_eq_left hj_lo]
            dsimp [caseBArcBucket]
            rw [hfl, hbase_eq hj_lo]
            by_cases hodd : j % 2 = 1
            · obtain ⟨i, hi_eq⟩ : ∃ i, j = 2 * i - 1 := ⟨(j + 1) / 2, by omega⟩
              have hj_eq : (⟨j, hj⟩ : Fin (2 * θ + t)) = ⟨2 * i - 1, by omega⟩ := by
                ext; exact hi_eq
              rw [hj_eq]
              have hi_simp : (j + 1) / 2 = i := by omega
              rw [hi_simp]
              have hi_simp2 : (2 * i - 1 + 1) / 2 = i := by omega
              have hraw : ∀ c : Fin 3, rawCaseBArcBucket θ t ⟨2 * i - 1, by omega⟩ c =
                  .inl (match c with
                    | 0 => .pairB i false | 1 => .pairS i false | 2 => .pairM i false) := by
                intro c; dsimp [rawCaseBArcBucket]
                rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by omega), ite_eq_left (by omega), hi_simp2]
              have hpair := triArcDiff_caseA_pair_first (θ := θ) (t := t) (i := i) f'
                (by omega) (by omega)
              rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl' : pairFlip (2 * θ) i <;>
                simp [hraw, swap02, hpair, caseBBucketValue,
                  signedPairSmall_def, signedPairMed_def, signedPairBig_def, hfl']
            · obtain ⟨i, hi_eq⟩ : ∃ i, j = 2 * i := ⟨(j + 1) / 2, by omega⟩
              have hj_eq : (⟨j, hj⟩ : Fin (2 * θ + t)) = ⟨2 * i, by omega⟩ := by
                ext; exact hi_eq
              rw [hj_eq]
              have hi_simp : (j + 1) / 2 = i := by omega
              rw [hi_simp]
              have hi_simp2 : (2 * i + 1) / 2 = i := by omega
              have hraw : ∀ c : Fin 3, rawCaseBArcBucket θ t ⟨2 * i, by omega⟩ c =
                  .inl (match c with
                    | 0 => .pairS i true | 1 => .pairM i true | 2 => .pairB i true) := by
                intro c; dsimp [rawCaseBArcBucket]
                rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by omega), ite_eq_right (by omega), hi_simp2]
              have hpair := triArcDiff_caseA_pair_second (θ := θ) (t := t) (i := i) f'
                (by omega) (by omega)
              rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl' : pairFlip (2 * θ) i <;>
                simp [hraw, swap02, hpair, caseBBucketValue,
                  signedPairSmall_def, signedPairMed_def, signedPairBig_def, hfl']
          · by_cases htop1 : j = 2 * θ - 2
            · subst htop1
              have hfl : caseBFlip θ t ⟨2 * θ - 2, hj⟩ = false := by
                dsimp [caseBFlip]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              dsimp [caseBArcBucket]
              rw [hfl]; dsimp [rawCaseBArcBucket]
              rw [ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right hj_lo, ite_eq_left rfl]
              dsimp [caseBBucketValue]
              have htf := triArcDiff_caseB_top_first (θ := θ) (t := t) (by omega) f'
              rcases fin3_cases a with rfl | rfl | rfl <;> rw [htf]
            · by_cases htop2 : j = 2 * θ - 1
              · subst htop2
                have hfl : caseBFlip θ t ⟨2 * θ - 1, hj⟩ = false := by
                  dsimp [caseBFlip]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                dsimp [caseBArcBucket]
                rw [hfl]; dsimp [rawCaseBArcBucket]
                rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right hj_lo, ite_eq_right htop1, ite_eq_left rfl]
                dsimp [caseBBucketValue]
                have hts := triArcDiff_caseB_top_second (θ := θ) (t := t) (by omega) f'
                rcases fin3_cases a with rfl | rfl | rfl <;> rw [hts]
              · have hfl : caseBFlip θ t ⟨j, hj⟩ = false := by
                  dsimp [caseBFlip]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                let m : Fin t := ⟨j - 2 * θ, by omega⟩
                have hm_eq : (⟨j, hj⟩ : Fin (2 * θ + t)) = ⟨2 * θ + m.1, by omega⟩ := by
                  ext; dsimp [m]; omega
                dsimp [caseBArcBucket]
                rw [hfl, hm_eq]
                have hbase_tail : (fun c ↦ caseBBaseLabel θ t f' (⟨2 * θ + m.1, by omega⟩, c)) =
                    (fun c ↦ caseABaseLabel θ t f' (⟨2 * θ + m.1, by omega⟩, c)) := by
                  ext c; dsimp [caseBBaseLabel]; split_ifs <;> omega
                rw [hbase_tail]; dsimp [rawCaseBArcBucket]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega)]
                dsimp [caseBBucketValue]
                rw [dite_eq_left (by omega)]
                have hm_idx : (⟨2 * θ + m.1 - 2 * θ, by omega⟩ : Fin t) = m := by ext; dsimp; omega
                rw [hm_idx]
                simp [triArcDiff_caseA_tail]

end CaseBDifferenceLabels

section CaseBAndC4Main

private def nextFin3 (a : Fin 3) : Fin 3 :=
  match a with | 0 => 1 | 1 => 2 | 2 => 0

private lemma directedCycle3_adj_nextFin3 (a : Fin 3) :
    (Digraph.directedCycle 3).Adj a (nextFin3 a) := by
  fin_cases a <;> rw [Digraph.directedCycle_adj] <;> decide

private theorem caseBBucketValue_abs_bounds {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2)
    {b : CaseABBucket}
    (hv : caseBBucketOk θ t (.inl b)) :
    match b with
    | .small01 _ => 2 * (θ : ℤ) - 1 ≤ |caseBBucketValue θ t f' (.inl b)| ∧
        |caseBBucketValue θ t f' (.inl b)| ≤ 2 * (θ : ℤ)
    | .pairS _ _ => (θ : ℤ) + 1 ≤ |caseBBucketValue θ t f' (.inl b)| ∧
        |caseBBucketValue θ t f' (.inl b)| ≤ 2 * (θ : ℤ) - 2
    | .med0 _ => 4 * (θ : ℤ) + 3 * (t : ℤ) - 4 ≤ |caseBBucketValue θ t f' (.inl b)| ∧
        |caseBBucketValue θ t f' (.inl b)| ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 2
    | .med1 _ => |caseBBucketValue θ t f' (.inl b)| = 4 * (θ : ℤ) + 3 * (t : ℤ) - 5 ∨
        |caseBBucketValue θ t f' (.inl b)| = 4 * (θ : ℤ) + 3 * (t : ℤ) - 3
    | .pairM _ _ => (θ : ℤ) + 3 * (t : ℤ) + 4 ≤ |caseBBucketValue θ t f' (.inl b)| ∧
        |caseBBucketValue θ t f' (.inl b)| ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 7
    | .big01 _ => 6 * (θ : ℤ) + 3 * (t : ℤ) - 6 ≤ |caseBBucketValue θ t f' (.inl b)| ∧
        |caseBBucketValue θ t f' (.inl b)| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
    | .pairB _ _ => 2 * (θ : ℤ) + 3 * (t : ℤ) + 3 ≤ |caseBBucketValue θ t f' (.inl b)| ∧
        |caseBBucketValue θ t f' (.inl b)| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 9
    | .tail _ _ => |caseBBucketValue θ t f' (.inl b)| ≤ 3 * (t : ℤ) - 2 := by
  have hθ : 7 ≤ θ := by omega
  have hθ' : (7 : ℤ) ≤ (θ : ℤ) := by omega
  have ht' : (2 : ℤ) ≤ (t : ℤ) := by omega
  cases b with
  | small01 idx =>
    rcases fin4_cases idx with rfl | rfl | rfl | rfl <;>
      dsimp only [caseBBucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | pairS i side =>
    dsimp [caseBBucketOk] at hv
    rcases hv with ⟨hi2, hiθ, _, _⟩
    cases side <;> simp only [caseBBucketValue, signedPairSmall_def, pairSmall_def] <;>
      split_ifs <;> first
        | (rw [abs_of_pos (by omega)]; omega)
        | (rw [abs_of_neg (by omega)]; omega)
  | med0 idx =>
    rcases fin2_cases idx with rfl | rfl <;>
      dsimp only [caseBBucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | med1 side =>
    cases side <;> dsimp [caseBBucketValue] <;> split_ifs <;> try simp only [abs_neg]
    · right; rw [abs_of_pos (by omega)]
    · right; rw [abs_of_pos (by omega)]
    · left; rw [abs_of_pos (by omega)]
    · left; rw [abs_of_pos (by omega)]
  | pairM i side =>
    dsimp [caseBBucketOk] at hv
    rcases hv with ⟨hi2, hiθ, hst, hsf⟩
    cases side
    · have hi3 : 3 ≤ i := hsf rfl
      simp only [caseBBucketValue, signedPairMed_def, pairMed_def]; push_cast
      split_ifs <;> first
        | (rw [abs_of_pos (by omega)]; omega)
        | (rw [abs_of_neg (by omega)]; omega)
    · have hilt : i < θ - 1 := hst rfl
      simp only [caseBBucketValue, signedPairMed_def, pairMed_def]; push_cast
      split_ifs <;> first
        | (rw [abs_of_pos (by omega)]; omega)
        | (rw [abs_of_neg (by omega)]; omega)
  | big01 idx =>
    rcases fin4_cases idx with rfl | rfl | rfl | rfl <;>
      dsimp only [caseBBucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | pairB i side =>
    dsimp [caseBBucketOk] at hv
    rcases hv with ⟨hi2, hiθ, hst, hsf⟩
    cases side
    · have hi3 : 3 ≤ i := hsf rfl
      simp only [caseBBucketValue, signedPairBig_def, pairBig_def]; push_cast
      split_ifs <;> first
        | (rw [abs_of_pos (by omega)]; omega)
        | (rw [abs_of_neg (by omega)]; omega)
    · have hilt : i < θ - 1 := hst rfl
      simp only [caseBBucketValue, signedPairBig_def, pairBig_def]; push_cast
      split_ifs <;> first
        | (rw [abs_of_pos (by omega)]; omega)
        | (rw [abs_of_neg (by omega)]; omega)
  | tail m a =>
    dsimp [caseBBucketOk] at hv
    dsimp [caseBBucketValue]
    rw [dite_eq_left hv]
    have hadj : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj
        (⟨m, hv⟩, a) (⟨m, hv⟩, nextFin3 a) := by
      rw [Digraph.disjointCopies_adj]; exact ⟨rfl, directedCycle3_adj_nextFin3 a⟩
    have hm_le := hf'_max _ _ hadj
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_apply,
      ← triArcDiff_eq_diffLabel_fin3 (g := fun c ↦ f' (⟨m, hv⟩, c))
        (directedCycle3_adj_nextFin3 a)] at hm_le
    exact hm_le

private theorem caseBBucketValue_inj_inr {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2)
    {k₁ : Fin 6} {b₂ : Sum CaseABBucket (Fin 6)}
    (hv₂ : caseBBucketOk θ t b₂)
    (heq : caseBBucketValue θ t f' (.inr k₁) = caseBBucketValue θ t f' b₂) :
    Sum.inr k₁ = b₂ := by
  have habs := congrArg abs heq
  cases b₂ with
  | inr k₂ =>
    rcases fin6_cases k₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases k₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (dsimp [caseBBucketValue] at heq; omega)
  | inl b =>
    have hb := caseBBucketValue_abs_bounds hθ_eq ht hf'_max hv₂
    cases b with
    | pairM i side =>
      dsimp [caseBBucketOk] at hv₂
      rcases hv₂ with ⟨hi2, hiθ, hst, _⟩
      cases side
      · rcases fin6_cases k₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [caseBBucketValue, signedPairMed_def, pairMed_def] at heq <;>
          push_cast at heq <;> split_ifs at heq <;> omega
      · have hilt : i < θ - 1 := hst rfl
        rcases fin6_cases k₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [caseBBucketValue, signedPairMed_def, pairMed_def] at heq <;>
          push_cast at heq <;> split_ifs at heq <;> omega
    | _ =>
      have hmag_k : |caseBBucketValue θ t f' (.inr k₁)| =
          match k₁ with
          | 0 => (θ : ℤ) + 3 * (t : ℤ) + 2
          | 1 => (θ : ℤ)
          | 2 => 2 * (θ : ℤ) + 3 * (t : ℤ) + 2
          | 3 => 2 * (θ : ℤ) + 3 * (t : ℤ) + 2
          | 4 => (θ : ℤ) + 3 * (t : ℤ) + 2
          | 5 => (θ : ℤ) := by
        rcases fin6_cases k₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp [caseBBucketValue] <;> (try simp only [abs_neg]) <;>
          exact abs_of_pos (by omega)
      rw [hmag_k] at habs
      dsimp only at hb
      rcases fin6_cases k₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at habs <;> omega

private def caseBBucketRank : CaseABBucket → ℕ
  | .tail _ _ => 0
  | .pairS _ _ => 1
  | .small01 _ => 2
  | .pairM _ _ => 3
  | .med1 _ => 4
  | .med0 _ => 5
  | .pairB _ _ => 6
  | .big01 _ => 7

private theorem caseBBucketValue_inj_tail {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2)
    {m₁ : ℕ} {a₁ : Fin 3} (hv₁ : m₁ < t) {b₂ : CaseABBucket}
    (hv₂ : caseBBucketOk θ t (.inl b₂))
    (heq : caseBBucketValue θ t f' (.inl (.tail m₁ a₁)) = caseBBucketValue θ t f' (.inl b₂)) :
    CaseABBucket.tail m₁ a₁ = b₂ := by
  have habs := congrArg abs heq
  have hb₁ := caseBBucketValue_abs_bounds hθ_eq ht hf'_max (b := .tail m₁ a₁) hv₁
  have hb₂ := caseBBucketValue_abs_bounds hθ_eq ht hf'_max (b := b₂) hv₂
  cases b₂ with
  | tail m₂ a₂ =>
    dsimp [caseBBucketOk] at hv₂
    dsimp [caseBBucketValue] at heq
    rw [dite_eq_left hv₁, dite_eq_left hv₂] at heq
    let p₁ : Fin t × Fin 3 := (⟨m₁, hv₁⟩, a₁)
    let q₁ : Fin t × Fin 3 := (⟨m₁, hv₁⟩, nextFin3 a₁)
    let p₂ : Fin t × Fin 3 := (⟨m₂, hv₂⟩, a₂)
    let q₂ : Fin t × Fin 3 := (⟨m₂, hv₂⟩, nextFin3 a₂)
    have hadj₁ : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₁ q₁ := by
      rw [Digraph.disjointCopies_adj]; exact ⟨rfl, directedCycle3_adj_nextFin3 a₁⟩
    have hadj₂ : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₂ q₂ := by
      rw [Digraph.disjointCopies_adj]; exact ⟨rfl, directedCycle3_adj_nextFin3 a₂⟩
    have hdiff_eq : diffLabel f' p₁ q₁ = diffLabel f' p₂ q₂ := by
      dsimp only [p₁, q₁, p₂, q₂]
      rw [diffLabel_apply,
        ← triArcDiff_eq_diffLabel_fin3 (g := fun c ↦ f' (⟨m₁, hv₁⟩, c))
          (directedCycle3_adj_nextFin3 a₁),
        diffLabel_apply,
        ← triArcDiff_eq_diffLabel_fin3 (g := fun c ↦ f' (⟨m₂, hv₂⟩, c))
          (directedCycle3_adj_nextFin3 a₂)]
      exact heq
    have hpq := hf'_gdl.2 hadj₁ hadj₂ hdiff_eq
    have hm_eq : m₁ = m₂ := congrArg (fun x : Fin t × Fin 3 ↦ x.1.1) hpq.1
    have ha_eq : a₁ = a₂ := congrArg (fun x : Fin t × Fin 3 ↦ x.2) hpq.1
    subst hm_eq; subst ha_eq; rfl
  | _ => dsimp only at hb₁ hb₂; omega

private theorem caseBBucketValue_inj_non_tail {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2)
    {b₁ b₂ : CaseABBucket}
    (hv₁ : caseBBucketOk θ t (.inl b₁))
    (hv₂ : caseBBucketOk θ t (.inl b₂))
    (hnot1 : ∀ m a, b₁ ≠ .tail m a) (hnot2 : ∀ m a, b₂ ≠ .tail m a)
    (hrank : caseBBucketRank b₁ ≤ caseBBucketRank b₂)
    (heq : caseBBucketValue θ t f' (.inl b₁) = caseBBucketValue θ t f' (.inl b₂)) :
    b₁ = b₂ := by
  have hθ : 7 ≤ θ := by omega
  have habs := congrArg abs heq
  have hb₁ := caseBBucketValue_abs_bounds hθ_eq ht hf'_max hv₁
  have hb₂ := caseBBucketValue_abs_bounds hθ_eq ht hf'_max hv₂
  cases b₁ with
  | tail m₁ a₁ => exact absurd rfl (hnot1 m₁ a₁)
  | pairS i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairS i₂ s₂ =>
      dsimp [caseBBucketOk] at hv₁ hv₂
      rcases hv₁ with ⟨hi₁2, hi₁θ, _, _⟩
      rcases hv₂ with ⟨hi₂2, hi₂θ, _, _⟩
      have hmag1 : |caseBBucketValue θ t f' (.inl (.pairS i₁ s₁))| =
          2 * (θ : ℤ) - (i₁ : ℤ) := by
        cases s₁ <;> simp only [caseBBucketValue, signedPairSmall_def, pairSmall_def] <;>
          split_ifs <;> first
            | (rw [abs_of_pos (by omega)]; omega)
            | (rw [abs_of_neg (by omega)]; omega)
      have hmag2 : |caseBBucketValue θ t f' (.inl (.pairS i₂ s₂))| =
          2 * (θ : ℤ) - (i₂ : ℤ) := by
        cases s₂ <;> simp only [caseBBucketValue, signedPairSmall_def, pairSmall_def] <;>
          split_ifs <;> first
            | (rw [abs_of_pos (by omega)]; omega)
            | (rw [abs_of_neg (by omega)]; omega)
      have hi_eq : i₁ = i₂ := by omega
      subst hi_eq
      have hs_eq : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;> cases hfl : pairFlip (2 * θ) i₁ <;>
          simp only [caseBBucketValue, signedPairSmall_def, pairSmall_def, hfl,
            Bool.false_eq_true, eq_self, ↓reduceIte] at heq <;>
          push_cast at heq <;> first | rfl | omega
      subst hs_eq; rfl
    | _ => dsimp [caseBBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | small01 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | small01 idx₂ =>
      rcases fin4_cases idx₁ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases idx₂ with rfl | rfl | rfl | rfl <;>
        first | rfl | (dsimp only [caseBBucketValue] at heq; split_ifs at heq <;> omega)
    | _ => dsimp [caseBBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | pairM i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairM i₂ s₂ =>
      dsimp [caseBBucketOk] at hv₁ hv₂
      have hmag1 : |caseBBucketValue θ t f' (.inl (.pairM i₁ s₁))| =
          4 * (θ : ℤ) + 3 * (t : ℤ) + 1 - 3 * (i₁ : ℤ) - if s₁ then 2 else 0 := by
        cases s₁ <;> cases hfl₁ : pairFlip (2 * θ) i₁ <;>
          dsimp [caseBBucketValue] <;>
          simp only [signedPairMed_def, pairMed_def, hfl₁, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;> push_cast <;>
          first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
      have hmag2 : |caseBBucketValue θ t f' (.inl (.pairM i₂ s₂))| =
          4 * (θ : ℤ) + 3 * (t : ℤ) + 1 - 3 * (i₂ : ℤ) - if s₂ then 2 else 0 := by
        cases s₂ <;> cases hfl₂ : pairFlip (2 * θ) i₂ <;>
          dsimp [caseBBucketValue] <;>
          simp only [signedPairMed_def, pairMed_def, hfl₂, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;> push_cast <;>
          first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
      have hi_eq : i₁ = i₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;> omega
      have hs_eq : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;>
          first | rfl | omega
      subst hi_eq; subst hs_eq; rfl
    | pairB i₂ y₂ =>
      dsimp [caseBBucketOk] at hv₁ hv₂
      dsimp [caseBBucketValue] at heq
      exact absurd heq.symm (exists_pairFlip_no_conflict (N := θ - 1) (by omega) (by omega)
        (by omega) hv₂.1 hv₂.2.1 hv₁.1 hv₁.2.1 y₂ s₁)
    | _ => dsimp [caseBBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | med1 s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | med1 s₂ =>
      cases s₁ <;> cases s₂ <;>
        first | rfl | (dsimp [caseBBucketValue] at heq; split_ifs at heq <;> omega)
    | med0 idx₂ =>
      rcases fin2_cases idx₂ with rfl | rfl <;> cases s₁ <;>
        dsimp [caseBBucketValue] at heq <;> split_ifs at heq <;> omega
    | pairB i₂ x₂ =>
      dsimp [caseBBucketOk] at hv₂
      dsimp [caseBBucketValue] at heq
      exact absurd heq.symm (caseAB_no_pi1_med_collision (N := θ - 1) (by omega) (by omega) ht
        hv₂.1 hv₂.2.1 (by omega) x₂ s₁)
    | _ => dsimp [caseBBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | med0 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | med0 idx₂ =>
      rcases fin2_cases idx₁ with rfl | rfl <;> rcases fin2_cases idx₂ with rfl | rfl <;>
        first | rfl | (dsimp [caseBBucketValue] at heq; split_ifs at heq <;> omega)
    | pairB i₂ x₂ =>
      dsimp [caseBBucketValue] at heq
      rcases fin2_cases idx₁ with rfl | rfl <;> cases x₂
      · exact absurd heq.symm (caseAB_no_pi0_med_collision (N := θ - 1) (t := t) false true)
      · exact absurd heq.symm (caseAB_no_pi0_med_collision (N := θ - 1) (t := t) true true)
      · exact absurd heq.symm (caseAB_no_pi0_med_collision (N := θ - 1) (t := t) false false)
      · exact absurd heq.symm (caseAB_no_pi0_med_collision (N := θ - 1) (t := t) true false)
    | _ => dsimp [caseBBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | pairB i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairB i₂ s₂ =>
      dsimp [caseBBucketOk] at hv₁ hv₂
      have hmag1 : |caseBBucketValue θ t f' (.inl (.pairB i₁ s₁))| =
          6 * (θ : ℤ) + 3 * (t : ℤ) + 1 - 4 * (i₁ : ℤ) - if s₁ then 2 else 0 := by
        cases s₁ <;> cases hfl₁ : pairFlip (2 * θ) i₁ <;>
          dsimp [caseBBucketValue] <;>
          simp only [signedPairBig_def, pairBig_def, hfl₁, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;> push_cast <;>
          first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
      have hmag2 : |caseBBucketValue θ t f' (.inl (.pairB i₂ s₂))| =
          6 * (θ : ℤ) + 3 * (t : ℤ) + 1 - 4 * (i₂ : ℤ) - if s₂ then 2 else 0 := by
        cases s₂ <;> cases hfl₂ : pairFlip (2 * θ) i₂ <;>
          dsimp [caseBBucketValue] <;>
          simp only [signedPairBig_def, pairBig_def, hfl₂, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;> push_cast <;>
          first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
      have hi_eq : i₁ = i₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;> omega
      have hs_eq : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;>
          first | rfl | omega
      subst hi_eq; subst hs_eq; rfl
    | _ => dsimp [caseBBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | big01 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | big01 idx₂ =>
      rcases fin4_cases idx₁ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases idx₂ with rfl | rfl | rfl | rfl <;>
        first | rfl | (dsimp only [caseBBucketValue] at heq; split_ifs at heq <;> omega)
    | _ => dsimp [caseBBucketRank] at hrank; dsimp only at hb₁ hb₂; omega

private theorem caseBBucketValue_inj {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2)
    {b₁ b₂ : Sum CaseABBucket (Fin 6)}
    (hv₁ : caseBBucketOk θ t b₁)
    (hv₂ : caseBBucketOk θ t b₂)
    (heq : caseBBucketValue θ t f' b₁ = caseBBucketValue θ t f' b₂) :
    b₁ = b₂ := by
  cases b₁ with
  | inr k₁ => exact caseBBucketValue_inj_inr hθ_eq ht hf'_max hv₂ heq
  | inl b₁' =>
    cases b₂ with
    | inr k₂ => exact (caseBBucketValue_inj_inr hθ_eq ht hf'_max hv₁ heq.symm).symm
    | inl b₂' =>
      congr 1
      by_cases h1 : ∃ m a, b₁' = .tail m a
      · rcases h1 with ⟨m₁, a₁, rfl⟩
        dsimp [caseBBucketOk] at hv₁
        exact caseBBucketValue_inj_tail hθ_eq ht hf'_gdl hf'_max hv₁ hv₂ heq
      · by_cases h2 : ∃ m a, b₂' = .tail m a
        · rcases h2 with ⟨m₂, a₂, rfl⟩
          dsimp [caseBBucketOk] at hv₂
          exact (caseBBucketValue_inj_tail hθ_eq ht hf'_gdl hf'_max hv₂ hv₁ heq.symm).symm
        · have hnot1 : ∀ m a, b₁' ≠ .tail m a := fun m a h ↦ h1 ⟨m, a, h⟩
          have hnot2 : ∀ m a, b₂' ≠ .tail m a := fun m a h ↦ h2 ⟨m, a, h⟩
          by_cases hrank : caseBBucketRank b₁' ≤ caseBBucketRank b₂'
          · exact caseBBucketValue_inj_non_tail hθ_eq ht hf'_max hv₁ hv₂ hnot1 hnot2 hrank heq
          · exact (caseBBucketValue_inj_non_tail hθ_eq ht hf'_max hv₂ hv₁ hnot2 hnot1
              (by omega) heq.symm).symm

private theorem caseBBucketValue_big01_not_one {θ t : ℕ} (hθ : 7 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) {idx : Fin 4} (hidx : idx ≠ 1) :
    |caseBBucketValue θ t f' (.inl (.big01 idx))| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 4 ∧
    |caseBBucketValue θ t f' (.inl (.big01 idx))| ≠ 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by
  rcases fin4_cases idx with rfl | rfl | rfl | rfl
  · dsimp [caseBBucketValue]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
      first | (rw [abs_le]; omega) | (intro heq; rw [abs_eq (by omega)] at heq; omega)
  · exact absurd rfl hidx
  · dsimp [caseBBucketValue]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
      first | (rw [abs_le]; omega) | (intro heq; rw [abs_eq (by omega)] at heq; omega)
  · dsimp [caseBBucketValue]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
      first | (rw [abs_le]; omega) | (intro heq; rw [abs_eq (by omega)] at heq; omega)

private theorem caseB_labeling_is_gdl {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ 3 * (t : ℤ) - 2) :
    IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3))
      (applyTriangleFlips (caseBFlip θ t) (caseBBaseLabel θ t f')) := by
  have hθ : 7 ≤ θ := by omega
  let f := applyTriangleFlips (caseBFlip θ t) (caseBBaseLabel θ t f')
  have hbij : Set.BijOn f Set.univ
      (Set.Icc 1 (Fintype.card (Fin (2 * θ + t) × Fin 3) : ℤ)) :=
    applyTriangleFlips_bijOn _ (caseBBaseLabel_bijOn (by omega) ht hf'_gdl.1)
  refine ⟨hbij, ?_⟩
  rintro ⟨j₁, a₁⟩ ⟨k₁, b₁⟩ ⟨j₂, a₂⟩ ⟨k₂, b₂⟩ hadj₁ hadj₂ hdiff
  rw [Digraph.disjointCopies_adj] at hadj₁ hadj₂
  rcases hadj₁ with ⟨rfl, hab₁⟩
  rcases hadj₂ with ⟨rfl, hab₂⟩
  rw [diffLabel_caseB_eq_bucket hθ f' hab₁, diffLabel_caseB_eq_bucket hθ f' hab₂] at hdiff
  have hbuck := caseBBucketValue_inj hθ_eq ht hf'_gdl hf'_max
    (caseBArcBucket_valid hθ ht j₁ a₁) (caseBArcBucket_valid hθ ht j₂ a₂) hdiff
  rcases caseBArcBucket_inj hθ hbuck with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  rw [Digraph.directedCycle_adj] at hab₁ hab₂
  exact Prod.ext rfl (Fin.ext (by omega))

/-- Inductive step for **Case B** (`n = 2θ + t`, `θ = 3t + 1`, `t ≥ 2`) of Lemma 7
(`Gracefull2019.tex`, lines 541–612). -/
theorem caseB_exists_bounded_labeling {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    (hind : HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) (3 * (t : ℤ) - 2)) :
    HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3))
      (3 * ((2 * θ + t : ℕ) : ℤ) - 2) := by
  have hθ : 7 ≤ θ := by omega
  obtain ⟨f', hf'_gdl, hf'_max, _⟩ := hind
  let f := applyTriangleFlips (caseBFlip θ t) (caseBBaseLabel θ t f')
  have hbound : (3 * ((2 * θ + t : ℕ) : ℤ) - 2) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by
    push_cast; ring
  refine ⟨f, caseB_labeling_is_gdl hθ_eq ht hf'_gdl hf'_max, ?_, ?_⟩
  · rintro ⟨j, a⟩ ⟨k, b⟩ hadj
    rw [Digraph.disjointCopies_adj] at hadj
    rcases hadj with ⟨rfl, hab⟩
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseB_eq_bucket hθ f' hab, hbound]
    have hv := caseBArcBucket_valid hθ ht j a
    generalize hbk : caseBArcBucket θ t j a = b at hv ⊢
    cases b with
    | inr k => rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [caseBBucketValue] <;> rw [abs_le] <;> omega
    | inl b' =>
      have hb := caseBBucketValue_abs_bounds hθ_eq ht hf'_max hv
      cases b' <;> dsimp [caseBBucketOk] at hv <;> simp only at hb <;> omega
  · rintro ⟨j₁, a₁⟩ ⟨k₁, b₁⟩ ⟨j₂, a₂⟩ ⟨k₂, b₂⟩ hadj₁ hadj₂ hm₁ hm₂
    rw [Digraph.disjointCopies_adj] at hadj₁ hadj₂
    rcases hadj₁ with ⟨rfl, hab₁⟩
    rcases hadj₂ with ⟨rfl, hab₂⟩
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseB_eq_bucket hθ f' hab₁, hbound] at hm₁
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseB_eq_bucket hθ f' hab₂, hbound] at hm₂
    have h_is_big1 : ∀ (j : Fin (2 * θ + t)) (a : Fin 3),
        |caseBBucketValue θ t f' (caseBArcBucket θ t j a)| = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 →
        caseBArcBucket θ t j a = .inl (.big01 1) := by
      intro j a hm
      have hv := caseBArcBucket_valid hθ ht j a
      generalize hbk : caseBArcBucket θ t j a = b at hm hv
      cases b with
      | inr k =>
        rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp [caseBBucketValue] at hm <;> rw [abs_eq (by omega)] at hm <;> omega
      | inl b' =>
        have hb := caseBBucketValue_abs_bounds hθ_eq ht hf'_max hv
        cases b' with
        | big01 idx =>
          by_contra hidx
          have hidx' : idx ≠ 1 := fun h ↦
            hidx (congrArg (fun x : Fin 4 ↦ Sum.inl (CaseABBucket.big01 x)) h)
          exact absurd hm (caseBBucketValue_big01_not_one hθ f' hidx').2
        | _ => dsimp [caseBBucketOk] at hv; simp only at hb; omega
    rcases caseBArcBucket_inj hθ
      ((h_is_big1 j₁ a₁ (by simpa using hm₁)).trans
        (h_is_big1 j₂ a₂ (by simpa using hm₂)).symm) with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [Digraph.directedCycle_adj] at hab₁ hab₂
    exact Prod.ext rfl (Fin.ext (by omega))

private def skipOneIndex (N : ℕ) (j : Fin (N - 1)) : Fin N :=
  if _h : j.1 = 0 then ⟨0, by omega⟩ else ⟨j.1 + 1, by omega⟩

private lemma skipOneIndex_val (N : ℕ) (j : Fin (N - 1)) :
    (skipOneIndex N j).1 = if j.1 = 0 then 0 else j.1 + 1 := by
  dsimp [skipOneIndex]; split_ifs <;> rfl

private def caseABInsertC4Label (θ t : ℕ) (fl : Bool)
    (f : Fin (2 * θ + t) × Fin 3 → ℤ) :
    Fin 4 ⊕ (Fin (2 * θ + t - 1) × Fin 3) → ℤ
  | .inl 0 => 3
  | .inl 1 => if fl then 4 * (θ : ℤ) + 3 * (t : ℤ) + 1 else 6 * (θ : ℤ) + 3 * (t : ℤ) + 1
  | .inl 2 => 1
  | .inl 3 => if fl then 6 * (θ : ℤ) + 3 * (t : ℤ) + 1 else 4 * (θ : ℤ) + 3 * (t : ℤ) + 1
  | .inr (j, a) => f (skipOneIndex (2 * θ + t) j, a) + 1

private theorem caseAB_insertC4_gdl {θ t : ℕ} (hθ : 4 ≤ θ) (ht : 2 ≤ t) (fl : Bool)
    {f : Fin (2 * θ + t) × Fin 3 → ℤ}
    (hf_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3)) f)
    (hf_t2 : ∀ a : Fin 3, f (⟨1, by omega⟩, a) =
      match a with
      | 0 => 2
      | 1 => if fl then 4 * (θ : ℤ) + 3 * (t : ℤ) else 6 * (θ : ℤ) + 3 * (t : ℤ)
      | 2 => if fl then 6 * (θ : ℤ) + 3 * (t : ℤ) else 4 * (θ : ℤ) + 3 * (t : ℤ))
    (hf_rest : ∀ (j : Fin (2 * θ + t)) (a b : Fin 3), j.1 ≠ 1 →
      (Digraph.directedCycle 3).Adj a b →
      |diffLabel f (j, a) (j, b)| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 4 ∧
      |diffLabel f (j, a) (j, b)| ≠ 4 * (θ : ℤ) + 3 * (t : ℤ)) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3))) := by
  let g := caseABInsertC4Label θ t fl f
  have hcard : (Fintype.card (Fin 4 ⊕ (Fin (2 * θ + t - 1) × Fin 3)) : ℤ) =
      6 * (θ : ℤ) + 3 * (t : ℤ) + 1 := by
    simp; omega
  have hcard_f : (Fintype.card (Fin (2 * θ + t) × Fin 3) : ℤ) =
      6 * (θ : ℤ) + 3 * (t : ℤ) := by
    simp; omega
  refine ⟨g, ?_, ?_⟩
  · apply bijOn_Icc_of_surjOn
    · intro v _
      rw [Set.mem_Icc, hcard]
      rcases v with v4 | ⟨j, a⟩
      · fin_cases v4 <;> dsimp [g, caseABInsertC4Label] <;> (try split_ifs) <;> omega
      · dsimp [g, caseABInsertC4Label]
        have hm := hf_gdl.1.1 (Set.mem_univ (skipOneIndex (2 * θ + t) j, a))
        rw [Set.mem_Icc, hcard_f] at hm; omega
    · intro z hz
      rw [Set.mem_Icc, hcard] at hz
      by_cases hz1 : z = 1
      · subst hz1; exact ⟨.inl 2, Set.mem_univ _, rfl⟩
      · have hz_f : z - 1 ∈ Set.Icc 1 (Fintype.card (Fin (2 * θ + t) × Fin 3) : ℤ) := by
          rw [Set.mem_Icc, hcard_f]; omega
        obtain ⟨⟨⟨j, hj⟩, a⟩, _, hfa⟩ := hf_gdl.1.2.2 hz_f
        by_cases hj1 : j = 1
        · subst hj1
          have hfin : (⟨1, hj⟩ : Fin (2 * θ + t)) = ⟨1, by omega⟩ := rfl
          rw [hfin, hf_t2 a] at hfa
          fin_cases a <;> dsimp only at hfa
          · exact ⟨.inl 0, Set.mem_univ _, by dsimp [g, caseABInsertC4Label]; omega⟩
          · exact ⟨.inl 1, Set.mem_univ _, by
              dsimp [g, caseABInsertC4Label]; split_ifs at hfa ⊢ <;> omega⟩
          · exact ⟨.inl 3, Set.mem_univ _, by
              dsimp [g, caseABInsertC4Label]; split_ifs at hfa ⊢ <;> omega⟩
        · by_cases hj0 : j = 0
          · subst hj0
            have hskip : skipOneIndex (2 * θ + t) ⟨0, by omega⟩ = ⟨0, hj⟩ := by
              ext; rw [skipOneIndex_val]; rfl
            refine ⟨.inr (⟨0, by omega⟩, a), Set.mem_univ _, ?_⟩
            dsimp [g, caseABInsertC4Label]
            rw [hskip, hfa]; ring
          · have hskip : skipOneIndex (2 * θ + t) ⟨j - 1, by omega⟩ = ⟨j, hj⟩ := by
              ext; rw [skipOneIndex_val]; dsimp only; rw [ite_eq_right (by omega)]; omega
            refine ⟨.inr (⟨j - 1, by omega⟩, a), Set.mem_univ _, ?_⟩
            dsimp [g, caseABInsertC4Label]
            rw [hskip, hfa]; ring
  · intro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hdiff
    rcases u₁ with u₁ | ⟨j₁, a₁⟩ <;> rcases v₁ with v₁ | ⟨k₁, b₁⟩ <;>
      rcases u₂ with u₂ | ⟨j₂, a₂⟩ <;> rcases v₂ with v₂ | ⟨k₂, b₂⟩
    all_goals try first
      | exact False.elim (Digraph.sum_adj_inl_inr _ _ _ _ hadj₁)
      | exact False.elim (Digraph.sum_adj_inr_inl _ _ _ _ hadj₁)
      | exact False.elim (Digraph.sum_adj_inl_inr _ _ _ _ hadj₂)
      | exact False.elim (Digraph.sum_adj_inr_inl _ _ _ _ hadj₂)
    · rw [Digraph.sum_adj_inl_inl, Digraph.directedCycle_adj] at hadj₁ hadj₂
      rcases fin4_cases u₁ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v₁ with rfl | rfl | rfl | rfl <;>
        (try exact False.elim (by revert hadj₁; decide)) <;>
        rcases fin4_cases u₂ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v₂ with rfl | rfl | rfl | rfl <;>
        (try exact False.elim (by revert hadj₂; decide)) <;>
        simp only [diffLabel_apply, g, caseABInsertC4Label] at hdiff <;>
        (try split_ifs at hdiff) <;>
        first | exact ⟨rfl, rfl⟩ | omega
    · rw [Digraph.sum_adj_inl_inl, Digraph.directedCycle_adj] at hadj₁
      rw [Digraph.sum_adj_inr_inr, Digraph.disjointCopies_adj] at hadj₂
      rcases hadj₂ with ⟨rfl, hab₂⟩
      let s₂ := skipOneIndex (2 * θ + t) j₂
      have hs₂_ne : s₂.1 ≠ 1 := by
        dsimp [s₂]; rw [skipOneIndex_val]; by_cases h : j₂.1 = 0 <;> simp [h]
      rcases hf_rest s₂ a₂ b₂ hs₂_ne hab₂ with ⟨hrest_le, hrest_ne⟩
      have hd₂ : diffLabel g (.inr (j₂, a₂)) (.inr (j₂, b₂)) =
          diffLabel f (s₂, a₂) (s₂, b₂) := by
        simp only [diffLabel_apply]; dsimp [g, caseABInsertC4Label, s₂]; ring
      rw [hd₂] at hdiff
      rcases fin4_cases u₁ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v₁ with rfl | rfl | rfl | rfl <;>
        (try exact False.elim (by revert hadj₁; decide))
      · have h_t2_01 : diffLabel f (⟨1, by omega⟩, 0) (⟨1, by omega⟩, 1) =
            diffLabel g (.inl 0) (.inl 1) := by
          simp only [diffLabel_apply]; dsimp [g, caseABInsertC4Label]; rw [hf_t2 0, hf_t2 1]
          cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] <;> omega
        rw [← h_t2_01] at hdiff
        have hpq := hf_gdl.2
          (by rw [Digraph.disjointCopies_adj]
              exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
          (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₂⟩) hdiff
        exact absurd (congrArg (fun x : Fin (2 * θ + t) × Fin 3 ↦ x.1.1) hpq.1) hs₂_ne.symm
      · simp only [diffLabel_apply] at hrest_le hrest_ne hdiff
        rcases abs_cases (f (s₂, b₂) - f (s₂, a₂)) with ⟨habs, hsign⟩ | ⟨habs, hsign⟩ <;>
          rw [habs] at hrest_le hrest_ne <;>
          dsimp [g, caseABInsertC4Label] at hdiff <;>
          cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] at hdiff <;> omega
      · simp only [diffLabel_apply] at hrest_le hrest_ne hdiff
        rcases abs_cases (f (s₂, b₂) - f (s₂, a₂)) with ⟨habs, hsign⟩ | ⟨habs, hsign⟩ <;>
          rw [habs] at hrest_le hrest_ne <;>
          dsimp [g, caseABInsertC4Label] at hdiff <;>
          cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] at hdiff <;> omega
      · have h_t2_20 : diffLabel f (⟨1, by omega⟩, 2) (⟨1, by omega⟩, 0) =
            diffLabel g (.inl 3) (.inl 0) := by
          simp only [diffLabel_apply]; dsimp [g, caseABInsertC4Label]; rw [hf_t2 2, hf_t2 0]
          cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] <;> omega
        rw [← h_t2_20] at hdiff
        have hpq := hf_gdl.2
          (by rw [Digraph.disjointCopies_adj]
              exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
          (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₂⟩) hdiff
        exact absurd (congrArg (fun x : Fin (2 * θ + t) × Fin 3 ↦ x.1.1) hpq.1) hs₂_ne.symm
    · rw [Digraph.sum_adj_inr_inr, Digraph.disjointCopies_adj] at hadj₁
      rw [Digraph.sum_adj_inl_inl, Digraph.directedCycle_adj] at hadj₂
      rcases hadj₁ with ⟨rfl, hab₁⟩
      let s₁ := skipOneIndex (2 * θ + t) j₁
      have hs₁_ne : s₁.1 ≠ 1 := by
        dsimp [s₁]; rw [skipOneIndex_val]; by_cases h : j₁.1 = 0 <;> simp [h]
      rcases hf_rest s₁ a₁ b₁ hs₁_ne hab₁ with ⟨hrest_le, hrest_ne⟩
      have hd₁ : diffLabel g (.inr (j₁, a₁)) (.inr (j₁, b₁)) =
          diffLabel f (s₁, a₁) (s₁, b₁) := by
        simp only [diffLabel_apply]; dsimp [g, caseABInsertC4Label, s₁]; ring
      rw [hd₁] at hdiff
      rcases fin4_cases u₂ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v₂ with rfl | rfl | rfl | rfl <;>
        (try exact False.elim (by revert hadj₂; decide))
      · have h_t2_01 : diffLabel f (⟨1, by omega⟩, 0) (⟨1, by omega⟩, 1) =
            diffLabel g (.inl 0) (.inl 1) := by
          simp only [diffLabel_apply]; dsimp [g, caseABInsertC4Label]; rw [hf_t2 0, hf_t2 1]
          cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] <;> omega
        rw [← h_t2_01] at hdiff
        have hpq := hf_gdl.2
          (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₁⟩)
          (by rw [Digraph.disjointCopies_adj]
              exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩) hdiff
        exact absurd (congrArg (fun x : Fin (2 * θ + t) × Fin 3 ↦ x.1.1) hpq.1) hs₁_ne
      · simp only [diffLabel_apply] at hrest_le hrest_ne hdiff
        rcases abs_cases (f (s₁, b₁) - f (s₁, a₁)) with ⟨habs, hsign⟩ | ⟨habs, hsign⟩ <;>
          rw [habs] at hrest_le hrest_ne <;>
          dsimp [g, caseABInsertC4Label] at hdiff <;>
          cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] at hdiff <;> omega
      · simp only [diffLabel_apply] at hrest_le hrest_ne hdiff
        rcases abs_cases (f (s₁, b₁) - f (s₁, a₁)) with ⟨habs, hsign⟩ | ⟨habs, hsign⟩ <;>
          rw [habs] at hrest_le hrest_ne <;>
          dsimp [g, caseABInsertC4Label] at hdiff <;>
          cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] at hdiff <;> omega
      · have h_t2_20 : diffLabel f (⟨1, by omega⟩, 2) (⟨1, by omega⟩, 0) =
            diffLabel g (.inl 3) (.inl 0) := by
          simp only [diffLabel_apply]; dsimp [g, caseABInsertC4Label]; rw [hf_t2 2, hf_t2 0]
          cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] <;> omega
        rw [← h_t2_20] at hdiff
        have hpq := hf_gdl.2
          (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₁⟩)
          (by rw [Digraph.disjointCopies_adj]
              exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩) hdiff
        exact absurd (congrArg (fun x : Fin (2 * θ + t) × Fin 3 ↦ x.1.1) hpq.1) hs₁_ne
    · rw [Digraph.sum_adj_inr_inr, Digraph.disjointCopies_adj] at hadj₁ hadj₂
      rcases hadj₁ with ⟨rfl, hab₁⟩
      rcases hadj₂ with ⟨rfl, hab₂⟩
      let s₁ := skipOneIndex (2 * θ + t) j₁
      let s₂ := skipOneIndex (2 * θ + t) j₂
      have hd_eq : diffLabel f (s₁, a₁) (s₁, b₁) = diffLabel f (s₂, a₂) (s₂, b₂) := by
        simp only [diffLabel_apply] at hdiff ⊢
        dsimp [g, caseABInsertC4Label, s₁, s₂] at hdiff ⊢; omega
      have hpq := hf_gdl.2
        (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₁⟩)
        (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₂⟩) hd_eq
      have hs_eq : s₁.1 = s₂.1 := congrArg (fun x : Fin (2 * θ + t) × Fin 3 ↦ x.1.1) hpq.1
      have hj_eq : j₁ = j₂ := by
        ext; dsimp [s₁, s₂] at hs_eq; simp only [skipOneIndex_val] at hs_eq
        split_ifs at hs_eq <;> omega
      subst hj_eq
      have ha_eq : a₁ = a₂ := congrArg (fun x : Fin (2 * θ + t) × Fin 3 ↦ x.2) hpq.1
      have hb_eq : b₁ = b₂ := congrArg (fun x : Fin (2 * θ + t) × Fin 3 ↦ x.2) hpq.2
      subst ha_eq; subst hb_eq; exact ⟨rfl, rfl⟩

/-- Lemma 8 (`Gracefull2019.tex`, lines 834–839), **Case A**:
`\overrightarrow{C_4} + n\overrightarrow{C_3}` admits a graceful difference labeling when
`n + 1 = 2θ + t` falls in Case A. -/
theorem caseA_exists_c4_labeling {θ t : ℕ}
    (hθ_lo : 3 * t - 2 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    (hind : HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) (3 * (t : ℤ) - 2)) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3))) := by
  have hθ : 4 ≤ θ := by omega
  obtain ⟨f', hf'_gdl, hf'_max, hf'_uniq⟩ := hind
  let f := applyTriangleFlips (caseAFlip θ t f') (caseABaseLabel θ t f')
  refine caseAB_insertC4_gdl hθ ht (caseABFlip01 θ t θ)
    (caseA_labeling_is_gdl hθ_lo hθ_hi ht hf'_gdl hf'_max hf'_uniq) ?_ ?_
  · intro a
    have hfl : caseAFlip θ t f' ⟨1, by omega⟩ = caseABFlip01 θ t θ := by simp [caseAFlip_def]
    have h01 : (1 : ℕ) ≠ 0 := by decide
    have hlt1 : (1 : ℕ) < 2 * θ := by omega
    cases hfl' : caseABFlip01 θ t θ <;> fin_cases a <;>
      dsimp only [f] <;>
      simp only [applyTriangleFlips_def, flipTriangle_def, hfl, hfl',
        caseABaseLabel_def, hlt1, h01, ↓reduceIte, ↓reduceDIte,
        Bool.false_eq_true, eq_self] <;>
      omega
  · intro j a b hj1 hab
    exact caseA_arc_not_c4_conflict hθ_lo hθ_hi ht hf'_max hj1 hab

/-- Lemma 8 (`Gracefull2019.tex`, lines 834–839), **Case B**:
`\overrightarrow{C_4} + n\overrightarrow{C_3}` admits a graceful difference labeling when
`n + 1 = 2θ + t` falls in Case B (`θ = 3t + 1`). -/
theorem caseB_exists_c4_labeling {θ t : ℕ}
    (hθ_eq : θ = 3 * t + 1) (ht : 2 ≤ t)
    (hind : HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) (3 * (t : ℤ) - 2)) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3))) := by
  have hθ : 7 ≤ θ := by omega
  obtain ⟨f', hf'_gdl, hf'_max, _⟩ := hind
  refine caseAB_insertC4_gdl (by omega) ht (caseABFlip01 θ t (θ - 1))
    (caseB_labeling_is_gdl hθ_eq ht hf'_gdl hf'_max) ?_ ?_
  · intro a
    have hfl : caseBFlip θ t ⟨1, by omega⟩ = caseABFlip01 θ t (θ - 1) := by simp [caseBFlip]
    have hne2 : (1 : ℕ) ≠ 2 * θ - 2 := by omega
    have hne1 : (1 : ℕ) ≠ 2 * θ - 1 := by omega
    have hne0 : (1 : ℕ) ≠ 0 := by decide
    have hlt1 : (1 : ℕ) < 2 * θ := by omega
    cases hfl' : caseABFlip01 θ t (θ - 1) <;> fin_cases a <;>
      simp only [applyTriangleFlips_def, flipTriangle_def, hfl, hfl'] <;>
      dsimp only [caseBBaseLabel] <;>
      simp only [caseABaseLabel_def, hne2, hne1, hne0, hlt1, ↓reduceIte, ↓reduceDIte,
        Bool.false_eq_true, eq_self] <;>
      omega
  · intro j a b hj1 hab
    rw [diffLabel_caseB_eq_bucket hθ f' hab]
    have hv := caseBArcBucket_valid hθ ht j a
    generalize hbk : caseBArcBucket θ t j a = bkt at hv ⊢
    cases bkt with
    | inr k =>
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [caseBBucketValue] <;> refine ⟨?_, ?_⟩ <;>
        first | (rw [abs_le]; omega) | (intro h; rw [abs_eq (by omega)] at h; omega)
    | inl b' =>
      have hb := caseBBucketValue_abs_bounds hθ_eq ht hf'_max hv
      cases b' with
      | big01 idx =>
        by_cases hidx : idx = 1
        · subst hidx
          exfalso
          let a₁ : Fin 3 := if caseBFlip θ t ⟨1, by omega⟩ then 2 else 0
          have h_t2 : caseBArcBucket θ t ⟨1, by omega⟩ a₁ = .inl (.big01 1) := by
            dsimp [caseBArcBucket, a₁]; split_ifs <;> rfl
          exact hj1 (congrArg Fin.val (caseBArcBucket_inj hθ (hbk.trans h_t2.symm)).1)
        · exact ⟨(caseBBucketValue_big01_not_one hθ f' hidx).1, by omega⟩
      | pairB i side =>
        dsimp [caseBBucketOk] at hv
        simp only [caseBBucketValue, signedPairBig_def, pairBig_def]
        push_cast
        cases side <;> cases pairFlip (2 * θ) i <;>
          simp only [Bool.false_eq_true, ite_true, ite_false] <;>
          refine ⟨?_, ?_⟩ <;> first
            | (rw [abs_le]; omega)
            | (intro h; rw [abs_eq (by omega)] at h; omega)
      | _ => dsimp [caseBBucketOk] at hv; simp only at hb; omega

end CaseBAndC4Main

end Papers.arxiv_1908_11300
