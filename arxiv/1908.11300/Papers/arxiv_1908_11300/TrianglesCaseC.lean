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
# Inductive Triangle Labelings: Case C (Lemmas 7 and 8)

This module formalizes **Case C** (`n = 2θ + t - 1`, `θ ∈ {3t - 1, 3t}`, `t ≥ 2`) of Lemma 7
(`Gracefull2019.tex`, lines 614–683, Tables 5–6) together with the Case C/D `\overrightarrow{C_4}`
insertion step of Lemma 8 (`Gracefull2019.tex`, lines 840–845):
1. `caseCBaseLabel`: Table 5 vertex labeling on `T_1, …, T_{2θ-1}` extended by `f'(v) + 3θ - 1` on
   `T_{2θ}, …, T_{2θ+t-1}`, proved bijective onto `{1, …, 6θ + 3t - 3}` (`caseCBaseLabel_bijOn`).
2. `caseCDFlip01` and `caseCFlip`: paired triangle conflict resolution on `\pi_2, …, \pi_{\theta-1}`
   combined with simultaneous flipping of `\pi_0 = (T_1, T_2)` and `\pi_1 = (T_3, T_4)` whenever a
   big difference label of `\pi_2, …, \pi_{\theta-1}` collides with an unflipped medium difference
   label of `\pi_0`, yielding `caseC_exists_bounded_labeling`.
3. `caseCD_insertC4_gdl` and `caseC_exists_c4_labeling`: replacing `T_3` by `\overrightarrow{C_4}`
   with new vertex label `6θ + 3t - 2 = 3(n - 1) + 4` (and reversing `\overrightarrow{C_4}` when
   `\pi_0` and `\pi_1` are flipped) yields a graceful difference labeling for
   `\overrightarrow{C_4} + (n - 1)\overrightarrow{C_3}`.
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

section CaseCVertexLabeling

/-- Table 5 (`Gracefull2019.tex`, lines 620–641) vertex labeling for Case C
(`n = 2θ + t - 1`, `θ ∈ {3t - 1, 3t}`), extended by `f'(m, a) + 3θ - 1` on the final `t`
triangles `T_{2θ}, …, T_{2θ+t-1}`. -/
def caseCBaseLabel (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ)
    (p : Fin (2 * θ + t - 1) × Fin 3) : ℤ :=
  let j := p.1.1
  let a := p.2
  if hj : j < 2 * θ - 1 then
    match a with
    | 0 => (j : ℤ) + 1
    | 1 =>
      if j = 0 then 2 * (θ : ℤ)
      else if j = 1 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 3
      else if j = 2 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
      else if j = 3 then 4 * (θ : ℤ) + 3 * (t : ℤ) - 3
      else if j = 4 then 2 * (θ : ℤ) + 2
      else if j % 2 = 1 then
        6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * (((j + 1) / 2 : ℕ) : ℤ) - 2
      else
        2 * (θ : ℤ) + (((j + 1) / 2 : ℕ) : ℤ)
    | 2 =>
      if j = 0 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 6
      else if j = 1 then 4 * (θ : ℤ) + 3 * (t : ℤ) - 2
      else if j = 2 then 2 * (θ : ℤ) + 1
      else if j = 3 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 5
      else if j = 4 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 7
      else if j % 2 = 1 then
        4 * (θ : ℤ) + 3 * (t : ℤ) - (((j + 1) / 2 : ℕ) : ℤ) - 1
      else
        6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * (((j + 1) / 2 : ℕ) : ℤ) - 3
  else
    f' (⟨j - (2 * θ - 1), by omega⟩, a) + 3 * (θ : ℤ) - 1

/-- Definitional unfolding of `caseCBaseLabel`. -/
lemma caseCBaseLabel_def (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ)
    (p : Fin (2 * θ + t - 1) × Fin 3) :
    caseCBaseLabel θ t f' p =
      let j := p.1.1
      let a := p.2
      if hj : j < 2 * θ - 1 then
        match a with
        | 0 => (j : ℤ) + 1
        | 1 =>
          if j = 0 then 2 * (θ : ℤ)
          else if j = 1 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 3
          else if j = 2 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
          else if j = 3 then 4 * (θ : ℤ) + 3 * (t : ℤ) - 3
          else if j = 4 then 2 * (θ : ℤ) + 2
          else if j % 2 = 1 then
            6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * (((j + 1) / 2 : ℕ) : ℤ) - 2
          else
            2 * (θ : ℤ) + (((j + 1) / 2 : ℕ) : ℤ)
        | 2 =>
          if j = 0 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 6
          else if j = 1 then 4 * (θ : ℤ) + 3 * (t : ℤ) - 2
          else if j = 2 then 2 * (θ : ℤ) + 1
          else if j = 3 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 5
          else if j = 4 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 7
          else if j % 2 = 1 then
            4 * (θ : ℤ) + 3 * (t : ℤ) - (((j + 1) / 2 : ℕ) : ℤ) - 1
          else
            6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * (((j + 1) / 2 : ℕ) : ℤ) - 3
      else
        f' (⟨j - (2 * θ - 1), by omega⟩, a) + 3 * (θ : ℤ) - 1 := rfl

theorem caseCBaseLabel_bijOn {θ t : ℕ} (hθ : 5 ≤ θ) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hbij' : Set.BijOn f' Set.univ (Set.Icc 1 (Fintype.card (Fin t × Fin 3) : ℤ))) :
    Set.BijOn (caseCBaseLabel θ t f') Set.univ
      (Set.Icc 1 (Fintype.card (Fin (2 * θ + t - 1) × Fin 3) : ℤ)) := by
  have hcard : (Fintype.card (Fin (2 * θ + t - 1) × Fin 3) : ℤ) =
      6 * (θ : ℤ) + 3 * (t : ℤ) - 3 := by
    simp; omega
  have hcard' : (Fintype.card (Fin t × Fin 3) : ℤ) = 3 * (t : ℤ) := by
    simp; omega
  apply bijOn_Icc_of_surjOn
  · rintro ⟨⟨j, hj_lt⟩, a⟩ _
    rw [Set.mem_Icc, hcard]
    by_cases hj : j < 2 * θ - 1
    · fin_cases a <;> dsimp [caseCBaseLabel] <;> split_ifs <;> omega
    · dsimp [caseCBaseLabel]
      rw [dite_eq_right (fun h ↦ absurd h hj)]
      have hmem := hbij'.1 (Set.mem_univ (⟨j - (2 * θ - 1), by omega⟩, a))
      rw [Set.mem_Icc, hcard'] at hmem
      omega
  · intro z hz
    rw [Set.mem_Icc, hcard] at hz
    refine ⟨?_, Set.mem_univ _, ?_⟩
    · by_cases hz1 : z ≤ 2 * (θ : ℤ) - 1
      · exact (⟨(z - 1).toNat, by omega⟩, 0)
      · by_cases hz2 : z ≤ 3 * (θ : ℤ) - 1
        · if z = 2 * (θ : ℤ) then exact (⟨0, by omega⟩, 1)
          else if z = 2 * (θ : ℤ) + 1 then exact (⟨2, by omega⟩, 2)
          else exact (⟨2 * (z - 2 * (θ : ℤ)).toNat, by omega⟩, 1)
        · by_cases hz3 : z ≤ 3 * (θ : ℤ) + 3 * (t : ℤ) - 1
          · have hmem : z - (3 * (θ : ℤ) - 1) ∈
                Set.Icc 1 (Fintype.card (Fin t × Fin 3) : ℤ) := by
              rw [Set.mem_Icc, hcard']; omega
            let p' := Classical.choose (hbij'.2.2 hmem)
            exact (⟨2 * θ - 1 + p'.1.1, by omega⟩, p'.2)
          · by_cases hz4 : z ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 2
            · if z = 4 * (θ : ℤ) + 3 * (t : ℤ) - 2 then exact (⟨1, by omega⟩, 2)
              else if z = 4 * (θ : ℤ) + 3 * (t : ℤ) - 3 then exact (⟨3, by omega⟩, 1)
              else exact (⟨2 * (4 * (θ : ℤ) + 3 * (t : ℤ) - 1 - z).toNat - 1, by omega⟩, 2)
            · if z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 3 then exact (⟨1, by omega⟩, 1)
              else if z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 4 then exact (⟨2, by omega⟩, 1)
              else if z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 then exact (⟨3, by omega⟩, 2)
              else if z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 6 then exact (⟨0, by omega⟩, 2)
              else if z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 7 then exact (⟨4, by omega⟩, 2)
              else if ((6 * (θ : ℤ) + 3 * (t : ℤ) - 2 - z).toNat) % 2 = 0 then
                exact (⟨2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) - 2 - z).toNat / 2) - 1, by omega⟩, 1)
              else
                exact (⟨2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) - 3 - z).toNat / 2), by omega⟩, 2)
    · by_cases hz1 : z ≤ 2 * (θ : ℤ) - 1
      · rw [dite_eq_left hz1]; dsimp [caseCBaseLabel]; split_ifs <;> omega
      · rw [dite_eq_right hz1]
        by_cases hz2 : z ≤ 3 * (θ : ℤ) - 1
        · rw [dite_eq_left hz2]; split_ifs <;> dsimp [caseCBaseLabel] <;> split_ifs <;> omega
        · rw [dite_eq_right hz2]
          by_cases hz3 : z ≤ 3 * (θ : ℤ) + 3 * (t : ℤ) - 1
          · rw [dite_eq_left hz3]
            have hmem : z - (3 * (θ : ℤ) - 1) ∈
                Set.Icc 1 (Fintype.card (Fin t × Fin 3) : ℤ) := by
              rw [Set.mem_Icc, hcard']; omega
            let p' := Classical.choose (hbij'.2.2 hmem)
            have hp' : f' p' = z - (3 * (θ : ℤ) - 1) := (Classical.choose_spec (hbij'.2.2 hmem)).2
            have hp'_mem := hbij'.1 (Set.mem_univ p')
            have hp'_lt : p'.1.1 < t := p'.1.2
            rw [Set.mem_Icc, hcard'] at hp'_mem
            dsimp [caseCBaseLabel]
            rw [dite_eq_right (by omega)]
            have hidx : (⟨2 * θ - 1 + p'.1.1 - (2 * θ - 1), by omega⟩ : Fin t) = p'.1 := by
              ext; dsimp only; omega
            rw [hidx, hp']; ring
          · rw [dite_eq_right hz3]
            by_cases hz4 : z ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 2
            · rw [dite_eq_left hz4]; split_ifs <;> dsimp [caseCBaseLabel] <;> split_ifs <;> omega
            · rw [dite_eq_right hz4]
              by_cases h63 : z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 3
              · rw [dite_eq_left h63]; dsimp [caseCBaseLabel]; split_ifs <;> omega
              · rw [dite_eq_right h63]
                by_cases h64 : z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
                · rw [dite_eq_left h64]; dsimp [caseCBaseLabel]; split_ifs <;> omega
                · rw [dite_eq_right h64]
                  by_cases h65 : z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 5
                  · rw [dite_eq_left h65]; dsimp [caseCBaseLabel]; split_ifs <;> omega
                  · rw [dite_eq_right h65]
                    by_cases h66 : z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 6
                    · rw [dite_eq_left h66]; dsimp [caseCBaseLabel]; split_ifs <;> omega
                    · rw [dite_eq_right h66]
                      by_cases h67 : z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 7
                      · rw [dite_eq_left h67]; dsimp [caseCBaseLabel]; split_ifs <;> omega
                      · rw [dite_eq_right h67]; split_ifs <;> dsimp [caseCBaseLabel] <;>
                          split_ifs <;> omega

end CaseCVertexLabeling

section CaseCDifferenceLabels

private theorem triArcDiff_caseC_zero {θ t : ℕ} (hθ : 5 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseCBaseLabel θ t f' (⟨0, by omega⟩, c)) a =
      match a with
      | 0 => 2 * (θ : ℤ) - 1
      | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 6
      | 2 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 7) := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseCBaseLabel] <;>
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] <;> (try simp) <;> omega

private theorem triArcDiff_caseC_one {θ t : ℕ} (hθ : 5 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseCBaseLabel θ t f' (⟨1, by omega⟩, c)) a =
      match a with
      | 0 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 5
      | 1 => -(2 * (θ : ℤ) - 1)
      | 2 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4) := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseCBaseLabel] <;>
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] <;> (try simp) <;> omega

private theorem triArcDiff_caseC_two {θ t : ℕ} (hθ : 5 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseCBaseLabel θ t f' (⟨2, by omega⟩, c)) a =
      match a with
      | 0 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 7
      | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 5)
      | 2 => -(2 * (θ : ℤ) - 2) := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseCBaseLabel] <;>
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] <;> (try simp) <;> omega

private theorem triArcDiff_caseC_three {θ t : ℕ} (hθ : 5 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseCBaseLabel θ t f' (⟨3, by omega⟩, c)) a =
      match a with
      | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 7
      | 1 => 2 * (θ : ℤ) - 2
      | 2 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 9) := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseCBaseLabel] <;>
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] <;> (try simp) <;> omega

private theorem triArcDiff_caseC_pair_first {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    {i : ℕ} (hi3 : 3 ≤ i) (hiθ : i ≤ θ - 1) (a : Fin 3) :
    triArcDiff (fun c ↦ caseCBaseLabel θ t f' (⟨2 * i - 1, by omega⟩, c)) a =
      match a with
      | 0 => pairBig (6 * θ + 3 * t - 2) i false
      | 1 => pairSmall (2 * θ - 1) i false
      | 2 => pairMed (2 * θ - 1) (6 * θ + 3 * t - 2) i false := by
  have h2θ1 : ((2 * θ - 1 : ℕ) : ℤ) = 2 * (θ : ℤ) - 1 := by omega
  have h6θ : ((6 * θ + 3 * t - 2 : ℕ) : ℤ) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by omega
  fin_cases a <;> simp only [triArcDiff_def, pairSmall_def, pairMed_def, pairBig_def] <;>
    dsimp [caseCBaseLabel] <;> rw [dite_eq_left (by omega), dite_eq_left (by omega)] <;>
    split_ifs <;> simp only [h2θ1, h6θ] <;> omega

private theorem triArcDiff_caseC_pair_second {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    {i : ℕ} (hi2 : 2 ≤ i) (hiθ : i ≤ θ - 1) (a : Fin 3) :
    triArcDiff (fun c ↦ caseCBaseLabel θ t f' (⟨2 * i, by omega⟩, c)) a =
      match a with
      | 0 => pairSmall (2 * θ - 1) i true
      | 1 => pairMed (2 * θ - 1) (6 * θ + 3 * t - 2) i true
      | 2 => pairBig (6 * θ + 3 * t - 2) i true := by
  have h2θ1 : ((2 * θ - 1 : ℕ) : ℤ) = 2 * (θ : ℤ) - 1 := by omega
  have h6θ : ((6 * θ + 3 * t - 2 : ℕ) : ℤ) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by omega
  fin_cases a <;> simp only [triArcDiff_def, pairSmall_def, pairMed_def, pairBig_def] <;>
    dsimp [caseCBaseLabel] <;> rw [dite_eq_left (by omega), dite_eq_left (by omega)] <;>
    split_ifs <;> simp only [h2θ1, h6θ] <;> omega

private theorem triArcDiff_caseC_tail {θ t : ℕ} (hθ : 1 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    (m : Fin t) (a : Fin 3) :
    triArcDiff (fun c ↦ caseCBaseLabel θ t f' (⟨2 * θ - 1 + m.1, by omega⟩, c)) a =
      triArcDiff (fun c ↦ f' (m, c)) a := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseCBaseLabel] <;> split_ifs <;>
    try (have hidx : (⟨2 * θ - 1 + m.1 - (2 * θ - 1), by omega⟩ : Fin t) = m := by
           ext; dsimp; omega
         rw [hidx])
  all_goals omega

end CaseCDifferenceLabels

section CaseCFlipAndBuckets

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, h⟩ <;> simp at h <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨_ | _ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

/-- Flip indicator for `\pi_0 = (T_1, T_2)` and `\pi_1 = (T_3, T_4)` in Cases C and D
(`Gracefull2019.tex`, lines 675–683): flip both `\pi_0` and `\pi_1` iff some pair
`\pi_i` (`2 ≤ i ≤ N`) has a big difference label colliding with an unflipped medium
difference label of `\pi_0` (`4θ + 3t - 6` or `-(4θ + 3t - 4)`). -/
def caseCDFlip01 (θ t N : ℕ) : Bool :=
  (List.range (N + 1)).any fun i ↦
    let x := pairFlip (2 * θ - 1) i
    decide (2 ≤ i) &&
      ((signedPairBig (6 * θ + 3 * t - 2) i false x == 4 * (θ : ℤ) + 3 * (t : ℤ) - 6) ||
       (signedPairBig (6 * θ + 3 * t - 2) i true x == 4 * (θ : ℤ) + 3 * (t : ℤ) - 6) ||
       (signedPairBig (6 * θ + 3 * t - 2) i false x == -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4)) ||
       (signedPairBig (6 * θ + 3 * t - 2) i true x == -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4)))

private theorem caseCDFlip01_eq_true_iff {θ t N : ℕ} :
    caseCDFlip01 θ t N = true ↔
      ∃ i, 2 ≤ i ∧ i ≤ N ∧
        let x := pairFlip (2 * θ - 1) i
        (signedPairBig (6 * θ + 3 * t - 2) i false x = 4 * (θ : ℤ) + 3 * (t : ℤ) - 6 ∨
         signedPairBig (6 * θ + 3 * t - 2) i true x = 4 * (θ : ℤ) + 3 * (t : ℤ) - 6 ∨
         signedPairBig (6 * θ + 3 * t - 2) i false x = -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4) ∨
         signedPairBig (6 * θ + 3 * t - 2) i true x = -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4)) := by
  simp only [caseCDFlip01, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hiN, hi2, hmatch⟩
    refine ⟨i, hi2, by omega, ?_⟩
    rcases hmatch with ((h1 | h2) | h3) | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rintro ⟨i, hi2, hiN, hmatch⟩
    refine ⟨i, by omega, hi2, ?_⟩
    rcases hmatch with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h4

private theorem findPairParentAux_some_imp_local {S₀ k b j : ℕ} {rel : Bool}
    (h : findPairParentAux S₀ k b = some (j, rel)) :
    2 ≤ j ∧ pairEdgeRel S₀ k j = some rel := by
  induction b with
  | zero => simp at h
  | succ b ih =>
    rw [findPairParentAux_succ] at h
    split_ifs at h with hb2
    cases hrel : pairEdgeRel S₀ k (b + 1) with
    | some r =>
      rw [hrel] at h; injection h with hp; injection hp with hj hr
      subst hj; subst hr; exact ⟨hb2, hrel⟩
    | none => rw [hrel] at h; exact ih h

private theorem pairFlip_two_mul_theta_sub_one_false {θ i : ℕ} (hθ : 5 ≤ θ)
    (hi : 4 * i = 2 * θ - 2 ∨ 4 * i = 2 * θ ∨ 4 * i = 2 * θ + 2 ∨ 4 * i = 2 * θ + 4) :
    pairFlip (2 * θ - 1) i = false := by
  rcases i with _ | _ | m
  · omega
  · omega
  · rw [pairFlip_add_two]
    cases hopt : findPairParentAux (2 * θ - 1) (m + 2) (m + 1) with
    | none => rfl
    | some p =>
      exfalso
      rcases p with ⟨j, rel⟩
      obtain ⟨hj2, hrel⟩ := findPairParentAux_some_imp_local hopt
      rw [pairEdgeRel_def] at hrel
      split_ifs at hrel <;> omega

/-- No big difference label of `\pi_i` (`2 ≤ i ≤ N ≤ θ - 1`) collides with either medium
difference label of `\pi_0` after applying `caseCDFlip01 θ t N`. -/
theorem caseCD_no_pi0_med_collision {θ t N i : ℕ} (hθ : 5 ≤ θ) (hN : N ≤ θ - 1)
    (hi2 : 2 ≤ i) (hiN : i ≤ N) (side : Bool) (idx : Fin 2) :
    signedPairBig (6 * θ + 3 * t - 2) i side (pairFlip (2 * θ - 1) i) ≠
      let v : ℤ := match idx with
        | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 6
        | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4)
      if caseCDFlip01 θ t N then -v else v := by
  have h6θ : ((6 * θ + 3 * t - 2 : ℕ) : ℤ) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by omega
  intro hcol
  dsimp only at hcol
  cases hfl : caseCDFlip01 θ t N
  · rw [hfl] at hcol
    simp only [Bool.false_eq_true, ↓reduceIte] at hcol
    have htrue : caseCDFlip01 θ t N = true := by
      refine caseCDFlip01_eq_true_iff.mpr ⟨i, hi2, hiN, ?_⟩
      rcases fin2_cases idx with rfl | rfl <;> cases side
      · exact Or.inl hcol
      · exact Or.inr (Or.inl hcol)
      · exact Or.inr (Or.inr (Or.inl hcol))
      · exact Or.inr (Or.inr (Or.inr hcol))
    rw [hfl] at htrue
    contradiction
  · rw [hfl] at hcol
    simp only [↓reduceIte] at hcol
    obtain ⟨i₀, hi₀2, hi₀N, hmatch⟩ := caseCDFlip01_eq_true_iff.mp hfl
    have hi₀_cases : 4 * i₀ = 2 * θ - 2 ∨ 4 * i₀ = 2 * θ ∨
        4 * i₀ = 2 * θ + 2 ∨ 4 * i₀ = 2 * θ + 4 := by
      rcases hmatch with h | h | h | h <;> cases hpf₀ : pairFlip (2 * θ - 1) i₀ <;>
        simp only [signedPairBig_def, pairBig_def, hpf₀, h6θ, Bool.false_eq_true,
          eq_self, ↓reduceIte] at h <;> omega
    have hi_cases : 4 * i = 2 * θ - 2 ∨ 4 * i = 2 * θ ∨
        4 * i = 2 * θ + 2 ∨ 4 * i = 2 * θ + 4 := by
      rcases fin2_cases idx with rfl | rfl <;> cases side <;>
        cases hpf : pairFlip (2 * θ - 1) i <;>
        simp only [signedPairBig_def, pairBig_def, hpf, h6θ, Bool.false_eq_true,
          eq_self, ↓reduceIte] at hcol <;> omega
    have hpf₀ := pairFlip_two_mul_theta_sub_one_false hθ hi₀_cases
    have hpf := pairFlip_two_mul_theta_sub_one_false hθ hi_cases
    rw [hpf₀] at hmatch
    rw [hpf] at hcol
    rcases fin2_cases idx with rfl | rfl <;> cases side <;>
      rcases hmatch with h | h | h | h <;>
      simp only [signedPairBig_def, pairBig_def, h6θ, Bool.false_eq_true,
        eq_self, ↓reduceIte] at h hcol <;> omega

/-- No big difference label of `\pi_i` (`2 ≤ i ≤ N`) collides with either medium difference
label of `\pi_1 = (T_3, T_4)` (parity obstruction: `6θ + 3t` vs `4θ + 3t - 5, 4θ + 3t - 7`). -/
theorem caseCD_no_pi1_med_collision {θ t i : ℕ} (hθ : 5 ≤ θ) (side fl : Bool) (idx : Fin 2) :
    signedPairBig (6 * θ + 3 * t - 2) i side (pairFlip (2 * θ - 1) i) ≠
      let v : ℤ := match idx with
        | 0 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 5)
        | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 7
      if fl then -v else v := by
  have h6θ : ((6 * θ + 3 * t - 2 : ℕ) : ℤ) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by omega
  intro h
  dsimp only at h
  rcases fin2_cases idx with rfl | rfl <;> cases side <;> cases fl <;>
    cases hpf : pairFlip (2 * θ - 1) i <;>
    simp only [signedPairBig_def, pairBig_def, hpf, h6θ, Bool.false_eq_true,
      eq_self, ↓reduceIte] at h <;> omega

private def caseCFlip (θ t : ℕ) (j : Fin (2 * θ + t - 1)) : Bool :=
  if j.1 < 4 then caseCDFlip01 θ t (θ - 1)
  else if j.1 < 2 * θ - 1 then pairFlip (2 * θ - 1) ((j.1 + 1) / 2)
  else false

/-- Shared arc-difference bucket type for Case C and the prefix of Case D (`T_1..T_{2θ-5}` and
tail triangles). -/
inductive CaseCDBucket where
  | small01 (idx : Fin 4)
  | pairS (i : ℕ) (side : Bool)
  | med0 (idx : Fin 2)
  | med1 (idx : Fin 2)
  | pairM (i : ℕ) (side : Bool)
  | big01 (idx : Fin 4)
  | pairB (i : ℕ) (side : Bool)
  | tail (m : ℕ) (a : Fin 3)
  deriving DecidableEq

/-- Value of each bucket in Case C (`S₀ = 2θ - 1`, `B₀ = 6θ + 3t - 2`, `N = θ - 1`). -/
def caseCBucketValue (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) : CaseCDBucket → ℤ
  | .small01 idx =>
    let v : ℤ := match idx with
      | 0 => 2 * (θ : ℤ) - 1
      | 1 => -(2 * (θ : ℤ) - 1)
      | 2 => -(2 * (θ : ℤ) - 2)
      | 3 => 2 * (θ : ℤ) - 2
    if caseCDFlip01 θ t (θ - 1) then -v else v
  | .pairS i side => signedPairSmall (2 * θ - 1) i side (pairFlip (2 * θ - 1) i)
  | .med0 idx =>
    let v : ℤ := match idx with
      | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 6
      | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 4)
    if caseCDFlip01 θ t (θ - 1) then -v else v
  | .med1 idx =>
    let v : ℤ := match idx with
      | 0 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 5)
      | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 7
    if caseCDFlip01 θ t (θ - 1) then -v else v
  | .pairM i side =>
    signedPairMed (2 * θ - 1) (6 * θ + 3 * t - 2) i side (pairFlip (2 * θ - 1) i)
  | .big01 idx =>
    let v : ℤ := match idx with
      | 0 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 7)
      | 1 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 5
      | 2 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 7
      | 3 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 9)
    if caseCDFlip01 θ t (θ - 1) then -v else v
  | .pairB i side => signedPairBig (6 * θ + 3 * t - 2) i side (pairFlip (2 * θ - 1) i)
  | .tail m a =>
    if hm : m < t then triArcDiff (fun c ↦ f' (⟨m, hm⟩, c)) a else 0

private def swap02 (a : Fin 3) : Fin 3 :=
  match a with | 0 => 2 | 1 => 1 | 2 => 0

private lemma swap02_inj {a₁ a₂ : Fin 3} (h : swap02 a₁ = swap02 a₂) : a₁ = a₂ := by
  fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | cases h

private def rawCaseCArcBucket (θ t : ℕ) (j : Fin (2 * θ + t - 1)) (a : Fin 3) : CaseCDBucket :=
  if j.1 = 0 then
    match a with | 0 => .small01 0 | 1 => .med0 0 | 2 => .big01 0
  else if j.1 = 1 then
    match a with | 0 => .big01 1 | 1 => .small01 1 | 2 => .med0 1
  else if j.1 = 2 then
    match a with | 0 => .big01 2 | 1 => .med1 0 | 2 => .small01 2
  else if j.1 = 3 then
    match a with | 0 => .med1 1 | 1 => .small01 3 | 2 => .big01 3
  else if j.1 < 2 * θ - 1 then
    let i := (j.1 + 1) / 2
    if j.1 % 2 = 1 then
      match a with | 0 => .pairB i false | 1 => .pairS i false | 2 => .pairM i false
    else
      match a with | 0 => .pairS i true | 1 => .pairM i true | 2 => .pairB i true
  else
    .tail (j.1 - (2 * θ - 1)) a

private def caseCArcBucket (θ t : ℕ) (j : Fin (2 * θ + t - 1)) (a : Fin 3) : CaseCDBucket :=
  rawCaseCArcBucket θ t j (if caseCFlip θ t j then swap02 a else a)

private theorem caseCArcBucket_valid {θ t : ℕ} (hθ : 5 ≤ θ) (ht : 2 ≤ t)
    (j : Fin (2 * θ + t - 1)) (a : Fin 3) :
    match caseCArcBucket θ t j a with
    | .pairS i side => 2 ≤ i ∧ i ≤ θ - 1 ∧ (side = false → 3 ≤ i)
    | .pairM i side => 2 ≤ i ∧ i ≤ θ - 1 ∧ (side = false → 3 ≤ i)
    | .pairB i side => 2 ≤ i ∧ i ≤ θ - 1 ∧ (side = false → 3 ≤ i)
    | .tail m _ => m < t
    | _ => True := by
  rcases j with ⟨j, hj⟩
  rcases fin3_cases a with rfl | rfl | rfl <;>
    dsimp [caseCArcBucket, rawCaseCArcBucket, swap02] <;> split_ifs <;>
    first
    | trivial
    | exact ⟨by omega, by omega, fun _ ↦ by omega⟩
    | exact ⟨by omega, by omega, fun h ↦ absurd h (by decide)⟩
    | omega

private def caseCBucketTriangle (θ : ℕ) : CaseCDBucket → ℕ
  | .small01 idx => idx.1
  | .med0 idx => idx.1
  | .med1 idx => idx.1 + 2
  | .big01 idx => idx.1
  | .pairS i side => if side then 2 * i else 2 * i - 1
  | .pairM i side => if side then 2 * i else 2 * i - 1
  | .pairB i side => if side then 2 * i else 2 * i - 1
  | .tail m _ => 2 * θ - 1 + m

private theorem caseCBucketTriangle_rawCaseCArcBucket {θ t : ℕ}
    (j : Fin (2 * θ + t - 1)) (a : Fin 3) :
    caseCBucketTriangle θ (rawCaseCArcBucket θ t j a) = j.1 := by
  rcases j with ⟨j, hj⟩
  dsimp [rawCaseCArcBucket]
  split_ifs <;> fin_cases a <;> dsimp [caseCBucketTriangle] <;> omega

private theorem rawCaseCArcBucket_inj {θ t : ℕ}
    {j₁ j₂ : Fin (2 * θ + t - 1)} {a₁ a₂ : Fin 3}
    (heq : rawCaseCArcBucket θ t j₁ a₁ = rawCaseCArcBucket θ t j₂ a₂) :
    j₁ = j₂ ∧ a₁ = a₂ := by
  have hj : j₁ = j₂ := by
    ext
    calc j₁.1 = caseCBucketTriangle θ (rawCaseCArcBucket θ t j₁ a₁) :=
          (caseCBucketTriangle_rawCaseCArcBucket j₁ a₁).symm
      _ = caseCBucketTriangle θ (rawCaseCArcBucket θ t j₂ a₂) :=
          congrArg (caseCBucketTriangle θ) heq
      _ = j₂.1 := caseCBucketTriangle_rawCaseCArcBucket j₂ a₂
  subst hj
  refine ⟨rfl, ?_⟩
  rcases j₁ with ⟨j, hj⟩
  rcases fin3_cases a₁ with rfl | rfl | rfl <;> rcases fin3_cases a₂ with rfl | rfl | rfl <;>
    dsimp [rawCaseCArcBucket] at heq <;> split_ifs at heq <;>
    simp only [CaseCDBucket.tail.injEq, Fin.ext_iff] at heq <;>
    first | rfl | omega

private theorem caseCArcBucket_inj {θ t : ℕ}
    {j₁ j₂ : Fin (2 * θ + t - 1)} {a₁ a₂ : Fin 3}
    (heq : caseCArcBucket θ t j₁ a₁ = caseCArcBucket θ t j₂ a₂) :
    j₁ = j₂ ∧ a₁ = a₂ := by
  obtain ⟨rfl, ha⟩ := rawCaseCArcBucket_inj heq
  refine ⟨rfl, ?_⟩
  by_cases hfl : caseCFlip θ t j₁ = true
  · simp only [hfl, ↓reduceIte] at ha; exact swap02_inj ha
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ha; exact ha

private theorem diffLabel_caseC_eq_bucket {θ t : ℕ} (hθ : 5 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    {j : Fin (2 * θ + t - 1)} {a b : Fin 3} (hab : (Digraph.directedCycle 3).Adj a b) :
    diffLabel (applyTriangleFlips (caseCFlip θ t) (caseCBaseLabel θ t f')) (j, a) (j, b) =
      caseCBucketValue θ t f' (caseCArcBucket θ t j a) := by
  have hadj : (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3)).Adj
      (j, a) (j, b) :=
    (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab⟩)
  rw [applyTriangleFlips_diffLabel _ _ hadj]
  rcases j with ⟨j, hj⟩
  by_cases h0 : j = 0
  · subst h0
    have hfl : caseCFlip θ t ⟨0, hj⟩ = caseCDFlip01 θ t (θ - 1) := by simp [caseCFlip]
    have hd0 := triArcDiff_caseC_zero hθ f'
    dsimp [caseCArcBucket]; rw [hfl]
    rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl01 : caseCDFlip01 θ t (θ - 1) <;>
      simp [rawCaseCArcBucket, swap02, hd0, caseCBucketValue, hfl01]
  · by_cases h1 : j = 1
    · subst h1
      have hfl : caseCFlip θ t ⟨1, hj⟩ = caseCDFlip01 θ t (θ - 1) := by simp [caseCFlip]
      have hd1 := triArcDiff_caseC_one hθ f'
      dsimp [caseCArcBucket]; rw [hfl]
      rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl01 : caseCDFlip01 θ t (θ - 1) <;>
        simp [rawCaseCArcBucket, swap02, hd1, caseCBucketValue, hfl01]
    · by_cases h2 : j = 2
      · subst h2
        have hfl : caseCFlip θ t ⟨2, hj⟩ = caseCDFlip01 θ t (θ - 1) := by simp [caseCFlip]
        have hd2 := triArcDiff_caseC_two hθ f'
        dsimp [caseCArcBucket]; rw [hfl]
        rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl01 : caseCDFlip01 θ t (θ - 1) <;>
          simp [rawCaseCArcBucket, swap02, hd2, caseCBucketValue, hfl01]
      · by_cases h3 : j = 3
        · subst h3
          have hfl : caseCFlip θ t ⟨3, hj⟩ = caseCDFlip01 θ t (θ - 1) := by simp [caseCFlip]
          have hd3 := triArcDiff_caseC_three hθ f'
          dsimp [caseCArcBucket]; rw [hfl]
          rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl01 : caseCDFlip01 θ t (θ - 1) <;>
            simp [rawCaseCArcBucket, swap02, hd3, caseCBucketValue, hfl01]
        · by_cases hj_lo : j < 2 * θ - 1
          · have hfl : caseCFlip θ t ⟨j, hj⟩ = pairFlip (2 * θ - 1) ((j + 1) / 2) := by
              dsimp [caseCFlip]; rw [ite_eq_right (by omega), ite_eq_left hj_lo]
            dsimp [caseCArcBucket]; rw [hfl]
            by_cases hodd : j % 2 = 1
            · obtain ⟨i, hi_eq⟩ : ∃ i, j = 2 * i - 1 := ⟨(j + 1) / 2, by omega⟩
              have hj_eq : (⟨j, hj⟩ : Fin (2 * θ + t - 1)) = ⟨2 * i - 1, by omega⟩ := by
                ext; exact hi_eq
              rw [hj_eq]
              have hi_simp : (j + 1) / 2 = i := by omega
              rw [hi_simp]
              have hi_simp2 : (2 * i - 1 + 1) / 2 = i := by omega
              have hraw : ∀ c : Fin 3, rawCaseCArcBucket θ t ⟨2 * i - 1, by omega⟩ c =
                  match c with
                  | 0 => .pairB i false | 1 => .pairS i false | 2 => .pairM i false := by
                intro c; dsimp [rawCaseCArcBucket]
                rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by omega), ite_eq_left (by omega), hi_simp2]
              have hpair := triArcDiff_caseC_pair_first (θ := θ) (t := t) (i := i) f'
                (by omega) (by omega)
              rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl' : pairFlip (2 * θ - 1) i <;>
                simp [hraw, swap02, hpair, caseCBucketValue,
                  signedPairSmall_def, signedPairMed_def, signedPairBig_def, hfl']
            · obtain ⟨i, hi_eq⟩ : ∃ i, j = 2 * i := ⟨(j + 1) / 2, by omega⟩
              have hj_eq : (⟨j, hj⟩ : Fin (2 * θ + t - 1)) = ⟨2 * i, by omega⟩ := by
                ext; exact hi_eq
              rw [hj_eq]
              have hi_simp : (j + 1) / 2 = i := by omega
              rw [hi_simp]
              have hi_simp2 : (2 * i + 1) / 2 = i := by omega
              have hraw : ∀ c : Fin 3, rawCaseCArcBucket θ t ⟨2 * i, by omega⟩ c =
                  match c with
                  | 0 => .pairS i true | 1 => .pairM i true | 2 => .pairB i true := by
                intro c; dsimp [rawCaseCArcBucket]
                rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by omega), ite_eq_right (by omega), hi_simp2]
              have hpair := triArcDiff_caseC_pair_second (θ := θ) (t := t) (i := i) f'
                (by omega) (by omega)
              rcases fin3_cases a with rfl | rfl | rfl <;> cases hfl' : pairFlip (2 * θ - 1) i <;>
                simp [hraw, swap02, hpair, caseCBucketValue,
                  signedPairSmall_def, signedPairMed_def, signedPairBig_def, hfl']
          · have hfl : caseCFlip θ t ⟨j, hj⟩ = false := by
              dsimp [caseCFlip]; rw [ite_eq_right (by omega), ite_eq_right hj_lo]
            let m : Fin t := ⟨j - (2 * θ - 1), by omega⟩
            have hm_eq : (⟨j, hj⟩ : Fin (2 * θ + t - 1)) = ⟨2 * θ - 1 + m.1, by omega⟩ := by
              ext; dsimp [m]; omega
            dsimp [caseCArcBucket]; rw [hfl, hm_eq]; dsimp [rawCaseCArcBucket]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
            dsimp [caseCBucketValue]; rw [dite_eq_left (by omega)]
            have hm_idx : (⟨2 * θ - 1 + m.1 - (2 * θ - 1), by omega⟩ : Fin t) = m := by
              ext; dsimp; omega
            rw [hm_idx]
            exact triArcDiff_caseC_tail (by omega) f' m a

private theorem caseCBucketValue_big01_inj {θ t : ℕ} (hθ : 5 ≤ θ) (ht : 2 ≤ t)
    (f' : Fin t × Fin 3 → ℤ) {idx₁ idx₂ : Fin 4}
    (heq : caseCBucketValue θ t f' (.big01 idx₁) = caseCBucketValue θ t f' (.big01 idx₂)) :
    idx₁ = idx₂ := by
  rcases fin4_cases idx₁ with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases idx₂ with rfl | rfl | rfl | rfl <;>
    dsimp [caseCBucketValue] at heq <;> split_ifs at heq <;> first | rfl | omega

private def caseCBucketRank : CaseCDBucket → ℕ
  | .tail _ _ => 0
  | .pairS _ _ => 1
  | .small01 _ => 2
  | .pairM _ _ => 3
  | .med1 _ => 4
  | .med0 _ => 5
  | .pairB _ _ => 6
  | .big01 _ => 7

private lemma caseCBucketValue_bounds {θ t : ℕ}
    (hθ_lo : 3 * t - 1 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ u v, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ (Fintype.card (Fin t × Fin 3) : ℤ) - 2)
    (b : CaseCDBucket)
    (hv : match b with
      | .pairS i side => 2 ≤ i ∧ i ≤ θ - 1 ∧ (side = false → 3 ≤ i)
      | .pairM i side => 2 ≤ i ∧ i ≤ θ - 1 ∧ (side = false → 3 ≤ i)
      | .pairB i side => 2 ≤ i ∧ i ≤ θ - 1 ∧ (side = false → 3 ≤ i)
      | .tail m _ => m < t
      | _ => True) :
    match b with
    | .small01 _ => 2 * (θ : ℤ) - 2 ≤ |caseCBucketValue θ t f' b| ∧
        |caseCBucketValue θ t f' b| ≤ 2 * (θ : ℤ) - 1
    | .pairS _ _ => (θ : ℤ) ≤ |caseCBucketValue θ t f' b| ∧
        |caseCBucketValue θ t f' b| ≤ 2 * (θ : ℤ) - 3
    | .med0 _ => 4 * (θ : ℤ) + 3 * (t : ℤ) - 6 ≤ |caseCBucketValue θ t f' b| ∧
        |caseCBucketValue θ t f' b| ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 4
    | .med1 _ => |caseCBucketValue θ t f' b| = 4 * (θ : ℤ) + 3 * (t : ℤ) - 7 ∨
        |caseCBucketValue θ t f' b| = 4 * (θ : ℤ) + 3 * (t : ℤ) - 5
    | .pairM _ _ => (θ : ℤ) + 3 * (t : ℤ) ≤ |caseCBucketValue θ t f' b| ∧
        |caseCBucketValue θ t f' b| ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 9
    | .big01 _ => 6 * (θ : ℤ) + 3 * (t : ℤ) - 9 ≤ |caseCBucketValue θ t f' b| ∧
        |caseCBucketValue θ t f' b| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 5
    | .pairB _ _ => 2 * (θ : ℤ) + 3 * (t : ℤ) ≤ |caseCBucketValue θ t f' b| ∧
        |caseCBucketValue θ t f' b| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 10
    | .tail _ _ => |caseCBucketValue θ t f' b| ≤ 3 * (t : ℤ) - 2 := by
  have hθ : 5 ≤ θ := by omega
  have hθ_lo' : 3 * (t : ℤ) - 1 ≤ (θ : ℤ) := by omega
  have hθ_hi' : (θ : ℤ) ≤ 3 * (t : ℤ) := by omega
  have ht' : (2 : ℤ) ≤ (t : ℤ) := by omega
  have hcard' : (Fintype.card (Fin t × Fin 3) : ℤ) - 2 = 3 * (t : ℤ) - 2 := by simp; omega
  rw [hcard'] at hf'_max
  cases b with
  | small01 idx =>
    rcases fin4_cases idx with rfl | rfl | rfl | rfl <;>
      dsimp [caseCBucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | pairS i s =>
    dsimp only at hv; dsimp [caseCBucketValue]; simp only [signedPairSmall_def, pairSmall_def]
    split_ifs <;> first
      | (rw [abs_of_pos (by omega)]; omega)
      | (rw [abs_of_neg (by omega)]; omega)
  | med0 idx =>
    rcases fin2_cases idx with rfl | rfl <;>
      dsimp [caseCBucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | med1 idx =>
    rcases fin2_cases idx with rfl | rfl
    · right; dsimp [caseCBucketValue]; split_ifs <;> simp only [abs_neg] <;>
        exact abs_of_pos (by omega)
    · left; dsimp [caseCBucketValue]; split_ifs <;> (try simp only [abs_neg]) <;>
        exact abs_of_pos (by omega)
  | pairM i s =>
    dsimp only at hv; dsimp [caseCBucketValue]; simp only [signedPairMed_def, pairMed_def]
    cases s <;> cases hpf : pairFlip (2 * θ - 1) i <;>
      simp only [Bool.false_eq_true, eq_self, ↓reduceIte]
    · have hi3 : 3 ≤ i := hv.2.2 rfl
      rw [abs_of_neg (by omega)]; omega
    · have hi3 : 3 ≤ i := hv.2.2 rfl
      rw [abs_of_pos (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  | big01 idx =>
    rcases fin4_cases idx with rfl | rfl | rfl | rfl <;>
      dsimp [caseCBucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | pairB i s =>
    dsimp only at hv; dsimp [caseCBucketValue]; simp only [signedPairBig_def, pairBig_def]
    split_ifs <;> first
      | (rw [abs_of_pos (by omega)]; omega)
      | (rw [abs_of_neg (by omega)]; omega)
  | tail m a =>
    dsimp only at hv; dsimp [caseCBucketValue]; rw [dite_eq_left hv]
    let m' : Fin t := ⟨m, hv⟩
    rcases fin3_cases a with rfl | rfl | rfl <;>
      first
      | (have hab' : (Digraph.directedCycle 3).Adj (0 : Fin 3) 1 := by
           rw [Digraph.directedCycle_adj]; decide
         have hm_le := hf'_max (m', 0) (m', 1)
           (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab'⟩)
         rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_apply] at hm_le
         rw [triArcDiff_eq_diffLabel_fin3 hab']
         exact hm_le)
      | (have hab' : (Digraph.directedCycle 3).Adj (1 : Fin 3) 2 := by
           rw [Digraph.directedCycle_adj]; decide
         have hm_le := hf'_max (m', 1) (m', 2)
           (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab'⟩)
         rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_apply] at hm_le
         rw [triArcDiff_eq_diffLabel_fin3 hab']
         exact hm_le)
      | (have hab' : (Digraph.directedCycle 3).Adj (2 : Fin 3) 0 := by
           rw [Digraph.directedCycle_adj]; decide
         have hm_le := hf'_max (m', 2) (m', 0)
           (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab'⟩)
         rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_apply] at hm_le
         rw [triArcDiff_eq_diffLabel_fin3 hab']
         exact hm_le)

private def caseCBucketOk (θ t : ℕ) : CaseCDBucket → Prop
  | .pairS i side => 2 ≤ i ∧ i ≤ θ - 1 ∧ (side = false → 3 ≤ i)
  | .pairM i side => 2 ≤ i ∧ i ≤ θ - 1 ∧ (side = false → 3 ≤ i)
  | .pairB i side => 2 ≤ i ∧ i ≤ θ - 1 ∧ (side = false → 3 ≤ i)
  | .tail m _ => m < t
  | _ => True

private theorem caseCBucketValue_inj_tail {θ t : ℕ}
    (hθ_lo : 3 * t - 1 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ u v, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ (Fintype.card (Fin t × Fin 3) : ℤ) - 2)
    {m₁ : ℕ} {a₁ : Fin 3} (hv₁ : m₁ < t) {b₂ : CaseCDBucket}
    (hv₂ : caseCBucketOk θ t b₂)
    (heq : caseCBucketValue θ t f' (.tail m₁ a₁) = caseCBucketValue θ t f' b₂) :
    CaseCDBucket.tail m₁ a₁ = b₂ := by
  have habs := congrArg abs heq
  have hb₁ := caseCBucketValue_bounds hθ_lo hθ_hi ht hf'_max (.tail m₁ a₁) hv₁
  have hb₂ := caseCBucketValue_bounds hθ_lo hθ_hi ht hf'_max b₂ hv₂
  cases b₂ with
  | tail m₂ a₂ =>
    dsimp [caseCBucketOk] at hv₂
    dsimp [caseCBucketValue] at heq
    rw [dite_eq_left hv₁, dite_eq_left hv₂] at heq
    let next : Fin 3 → Fin 3 := fun a ↦ match a with | 0 => 1 | 1 => 2 | 2 => 0
    have hcyc : ∀ a : Fin 3, (Digraph.directedCycle 3).Adj a (next a) := fun a ↦ by
      rcases fin3_cases a with rfl | rfl | rfl <;> rw [Digraph.directedCycle_adj] <;> decide
    have hadj₁' : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj
        (⟨m₁, hv₁⟩, a₁) (⟨m₁, hv₁⟩, next a₁) :=
      (Digraph.disjointCopies_adj _ _ _ _).mpr ⟨rfl, hcyc a₁⟩
    have hadj₂' : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj
        (⟨m₂, hv₂⟩, a₂) (⟨m₂, hv₂⟩, next a₂) :=
      (Digraph.disjointCopies_adj _ _ _ _).mpr ⟨rfl, hcyc a₂⟩
    have hd_eq : diffLabel f' (⟨m₁, hv₁⟩, a₁) (⟨m₁, hv₁⟩, next a₁) =
        diffLabel f' (⟨m₂, hv₂⟩, a₂) (⟨m₂, hv₂⟩, next a₂) := by
      have hd1 : diffLabel f' (⟨m₁, hv₁⟩, a₁) (⟨m₁, hv₁⟩, next a₁) =
          triArcDiff (fun c ↦ f' (⟨m₁, hv₁⟩, c)) a₁ := by
        rcases fin3_cases a₁ with rfl | rfl | rfl <;> rfl
      have hd2 : diffLabel f' (⟨m₂, hv₂⟩, a₂) (⟨m₂, hv₂⟩, next a₂) =
          triArcDiff (fun c ↦ f' (⟨m₂, hv₂⟩, c)) a₂ := by
        rcases fin3_cases a₂ with rfl | rfl | rfl <;> rfl
      rw [hd1, hd2]
      exact heq
    have hpq := hf'_gdl.2 hadj₁' hadj₂' hd_eq
    have hm_eq : m₁ = m₂ := congrArg (fun x : Fin t × Fin 3 ↦ x.1.1) hpq.1
    have ha_eq : a₁ = a₂ := congrArg (fun x : Fin t × Fin 3 ↦ x.2) hpq.1
    subst hm_eq; subst ha_eq; rfl
  | _ => dsimp only at hb₁ hb₂; omega

private theorem caseCBucketValue_inj_non_tail {θ t : ℕ}
    (hθ_lo : 3 * t - 1 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ u v, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ (Fintype.card (Fin t × Fin 3) : ℤ) - 2)
    {b₁ b₂ : CaseCDBucket}
    (hv₁ : caseCBucketOk θ t b₁) (hv₂ : caseCBucketOk θ t b₂)
    (hnot1 : ∀ m a, b₁ ≠ .tail m a) (hnot2 : ∀ m a, b₂ ≠ .tail m a)
    (hrank : caseCBucketRank b₁ ≤ caseCBucketRank b₂)
    (heq : caseCBucketValue θ t f' b₁ = caseCBucketValue θ t f' b₂) :
    b₁ = b₂ := by
  have hθ : 5 ≤ θ := by omega
  have habs := congrArg abs heq
  have hb₁ := caseCBucketValue_bounds hθ_lo hθ_hi ht hf'_max b₁ hv₁
  have hb₂ := caseCBucketValue_bounds hθ_lo hθ_hi ht hf'_max b₂ hv₂
  cases b₁ with
  | tail m₁ a₁ => exact absurd rfl (hnot1 m₁ a₁)
  | pairS i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairS i₂ s₂ =>
      dsimp [caseCBucketOk] at hv₁ hv₂
      have hmag1 : |caseCBucketValue θ t f' (.pairS i₁ s₁)| =
          2 * (θ : ℤ) - 1 - (i₁ : ℤ) := by
        cases s₁ <;> cases hfl₁ : pairFlip (2 * θ - 1) i₁ <;>
          dsimp [caseCBucketValue] <;>
          simp only [signedPairSmall_def, pairSmall_def, hfl₁, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;>
          first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
      have hmag2 : |caseCBucketValue θ t f' (.pairS i₂ s₂)| =
          2 * (θ : ℤ) - 1 - (i₂ : ℤ) := by
        cases s₂ <;> cases hfl₂ : pairFlip (2 * θ - 1) i₂ <;>
          dsimp [caseCBucketValue] <;>
          simp only [signedPairSmall_def, pairSmall_def, hfl₂, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;>
          first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
      have hi_eq : i₁ = i₂ := by omega
      subst hi_eq
      have hs_eq : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;> cases hfl : pairFlip (2 * θ - 1) i₁ <;>
          dsimp [caseCBucketValue] at heq <;>
          simp only [signedPairSmall_def, pairSmall_def, hfl, Bool.false_eq_true,
            eq_self, ↓reduceIte] at heq <;>
          first | rfl | omega
      subst hs_eq; rfl
    | _ => dsimp [caseCBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | small01 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | small01 idx₂ =>
      rcases fin4_cases idx₁ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases idx₂ with rfl | rfl | rfl | rfl <;>
        first | rfl | (dsimp [caseCBucketValue] at heq; split_ifs at heq <;> omega)
    | _ => dsimp [caseCBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | pairM i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairM i₂ s₂ =>
      dsimp [caseCBucketOk] at hv₁ hv₂
      have hmag1 : |caseCBucketValue θ t f' (.pairM i₁ s₁)| =
          4 * (θ : ℤ) + 3 * (t : ℤ) - 1 - 3 * (i₁ : ℤ) - if s₁ then 2 else 0 := by
        cases s₁ <;> cases hfl₁ : pairFlip (2 * θ - 1) i₁ <;>
          dsimp [caseCBucketValue] <;>
          simp only [signedPairMed_def, pairMed_def, hfl₁, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;>
          first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
      have hmag2 : |caseCBucketValue θ t f' (.pairM i₂ s₂)| =
          4 * (θ : ℤ) + 3 * (t : ℤ) - 1 - 3 * (i₂ : ℤ) - if s₂ then 2 else 0 := by
        cases s₂ <;> cases hfl₂ : pairFlip (2 * θ - 1) i₂ <;>
          dsimp [caseCBucketValue] <;>
          simp only [signedPairMed_def, pairMed_def, hfl₂, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;>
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
      dsimp [caseCBucketOk] at hv₁ hv₂
      dsimp [caseCBucketValue] at heq
      exact absurd heq.symm (exists_pairFlip_no_conflict (N := θ - 1)
        (by omega) (by omega) (by omega) hv₂.1 hv₂.2.1 hv₁.1 hv₁.2.1 y₂ s₁)
    | _ => dsimp [caseCBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | med1 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | med1 idx₂ =>
      rcases fin2_cases idx₁ with rfl | rfl <;> rcases fin2_cases idx₂ with rfl | rfl <;>
        first | rfl | (dsimp [caseCBucketValue] at heq; split_ifs at heq <;> omega)
    | med0 idx₂ =>
      rcases fin2_cases idx₁ with rfl | rfl <;> rcases fin2_cases idx₂ with rfl | rfl <;>
        (dsimp [caseCBucketValue] at heq; split_ifs at heq <;> omega)
    | pairB i₂ s₂ =>
      dsimp [caseCBucketOk] at hv₂
      dsimp [caseCBucketValue] at heq
      exact absurd heq.symm (caseCD_no_pi1_med_collision hθ s₂ (caseCDFlip01 θ t (θ - 1)) idx₁)
    | _ => dsimp [caseCBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | med0 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | med0 idx₂ =>
      rcases fin2_cases idx₁ with rfl | rfl <;> rcases fin2_cases idx₂ with rfl | rfl <;>
        first | rfl | (dsimp [caseCBucketValue] at heq; split_ifs at heq <;> omega)
    | pairB i₂ s₂ =>
      dsimp [caseCBucketOk] at hv₂
      dsimp [caseCBucketValue] at heq
      exact absurd heq.symm (caseCD_no_pi0_med_collision hθ le_rfl hv₂.1 hv₂.2.1 s₂ idx₁)
    | _ => dsimp [caseCBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | pairB i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairB i₂ s₂ =>
      dsimp [caseCBucketOk] at hv₁ hv₂
      have hmag1 : |caseCBucketValue θ t f' (.pairB i₁ s₁)| =
          6 * (θ : ℤ) + 3 * (t : ℤ) - 2 - 4 * (i₁ : ℤ) - if s₁ then 2 else 0 := by
        cases s₁ <;> cases hfl₁ : pairFlip (2 * θ - 1) i₁ <;>
          dsimp [caseCBucketValue] <;>
          simp only [signedPairBig_def, pairBig_def, hfl₁, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;>
          first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
      have hmag2 : |caseCBucketValue θ t f' (.pairB i₂ s₂)| =
          6 * (θ : ℤ) + 3 * (t : ℤ) - 2 - 4 * (i₂ : ℤ) - if s₂ then 2 else 0 := by
        cases s₂ <;> cases hfl₂ : pairFlip (2 * θ - 1) i₂ <;>
          dsimp [caseCBucketValue] <;>
          simp only [signedPairBig_def, pairBig_def, hfl₂, Bool.false_eq_true,
            eq_self, ↓reduceIte] <;>
          first | (rw [abs_of_pos (by omega)]; omega) | (rw [abs_of_neg (by omega)]; omega)
      have hi_eq : i₁ = i₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;> omega
      have hs_eq : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] at hmag1 hmag2 <;>
          first | rfl | omega
      subst hi_eq; subst hs_eq; rfl
    | _ => dsimp [caseCBucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | big01 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | big01 idx₂ => exact congrArg CaseCDBucket.big01 (caseCBucketValue_big01_inj hθ ht f' heq)
    | _ => dsimp [caseCBucketRank] at hrank; dsimp only at hb₁ hb₂; omega

private theorem caseCBucketValue_inj {θ t : ℕ}
    (hθ_lo : 3 * t - 1 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ u v, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ (Fintype.card (Fin t × Fin 3) : ℤ) - 2)
    {b₁ b₂ : CaseCDBucket}
    (hv₁ : caseCBucketOk θ t b₁)
    (hv₂ : caseCBucketOk θ t b₂)
    (heq : caseCBucketValue θ t f' b₁ = caseCBucketValue θ t f' b₂) :
    b₁ = b₂ := by
  by_cases h1 : ∃ m a, b₁ = .tail m a
  · rcases h1 with ⟨m₁, a₁, rfl⟩
    dsimp [caseCBucketOk] at hv₁
    exact caseCBucketValue_inj_tail hθ_lo hθ_hi ht hf'_gdl hf'_max hv₁ hv₂ heq
  · by_cases h2 : ∃ m a, b₂ = .tail m a
    · rcases h2 with ⟨m₂, a₂, rfl⟩
      dsimp [caseCBucketOk] at hv₂
      exact (caseCBucketValue_inj_tail hθ_lo hθ_hi ht hf'_gdl hf'_max hv₂ hv₁ heq.symm).symm
    · have hnot1 : ∀ m a, b₁ ≠ .tail m a := fun m a h ↦ h1 ⟨m, a, h⟩
      have hnot2 : ∀ m a, b₂ ≠ .tail m a := fun m a h ↦ h2 ⟨m, a, h⟩
      by_cases hrank : caseCBucketRank b₁ ≤ caseCBucketRank b₂
      · exact caseCBucketValue_inj_non_tail hθ_lo hθ_hi ht hf'_max hv₁ hv₂ hnot1 hnot2 hrank heq
      · exact (caseCBucketValue_inj_non_tail hθ_lo hθ_hi ht hf'_max hv₂ hv₁ hnot2 hnot1
          (by omega) heq.symm).symm

private theorem caseCBucketValue_big01_not_one {θ t : ℕ} (hθ : 5 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) {idx : Fin 4} (hidx : idx ≠ 1) :
    |caseCBucketValue θ t f' (.big01 idx)| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 7 ∧
    |caseCBucketValue θ t f' (.big01 idx)| ≠ 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 := by
  rcases fin4_cases idx with rfl | rfl | rfl | rfl
  · dsimp [caseCBucketValue]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
      first | (rw [abs_le]; omega) | (intro heq; rw [abs_eq (by omega)] at heq; omega)
  · exact absurd rfl hidx
  · dsimp [caseCBucketValue]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
      first | (rw [abs_le]; omega) | (intro heq; rw [abs_eq (by omega)] at heq; omega)
  · dsimp [caseCBucketValue]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
      first | (rw [abs_le]; omega) | (intro heq; rw [abs_eq (by omega)] at heq; omega)

end CaseCFlipAndBuckets

section CaseCMain

private theorem caseC_labeling_is_gdl {θ t : ℕ}
    (hθ_lo : 3 * t - 1 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ u v, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ (Fintype.card (Fin t × Fin 3) : ℤ) - 2) :
    IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3))
      (applyTriangleFlips (caseCFlip θ t) (caseCBaseLabel θ t f')) := by
  have hθ : 5 ≤ θ := by omega
  have hθ_lo' : 3 * (t : ℤ) - 1 ≤ (θ : ℤ) := by omega
  have hθ_hi' : (θ : ℤ) ≤ 3 * (t : ℤ) := by omega
  have ht' : (2 : ℤ) ≤ (t : ℤ) := by omega
  refine ⟨applyTriangleFlips_bijOn _ (caseCBaseLabel_bijOn hθ ht hf'_gdl.1), ?_⟩
  rintro ⟨j₁, a₁⟩ ⟨k₁, b₁⟩ ⟨j₂, a₂⟩ ⟨k₂, b₂⟩ hadj₁ hadj₂ hdiff
  rw [Digraph.disjointCopies_adj] at hadj₁ hadj₂
  rcases hadj₁ with ⟨rfl, hab₁⟩
  rcases hadj₂ with ⟨rfl, hab₂⟩
  rw [diffLabel_caseC_eq_bucket hθ f' hab₁, diffLabel_caseC_eq_bucket hθ f' hab₂] at hdiff
  have hbuck := caseCBucketValue_inj hθ_lo hθ_hi ht hf'_gdl hf'_max
    (caseCArcBucket_valid hθ ht j₁ a₁) (caseCArcBucket_valid hθ ht j₂ a₂) hdiff
  rcases caseCArcBucket_inj hbuck with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  rw [Digraph.directedCycle_adj] at hab₁ hab₂
  exact Prod.ext rfl (Fin.ext (by omega))

/-- Inductive step for **Case C** (`n = 2θ + t - 1`, `θ ∈ {3t - 1, 3t}`, `t ≥ 2`) of Lemma 7
(`Gracefull2019.tex`, lines 614–683). -/
theorem caseC_exists_bounded_labeling {θ t : ℕ}
    (hθ_lo : 3 * t - 1 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    (hind : HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) (3 * (t : ℤ) - 2)) :
    HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3))
      (3 * ((2 * θ + t - 1 : ℕ) : ℤ) - 2) := by
  have hθ : 5 ≤ θ := by omega
  have hθ_lo' : 3 * (t : ℤ) - 1 ≤ (θ : ℤ) := by omega
  have hθ_hi' : (θ : ℤ) ≤ 3 * (t : ℤ) := by omega
  have ht' : (2 : ℤ) ≤ (t : ℤ) := by omega
  obtain ⟨f', hf'_gdl, hf'_max, _⟩ := hind
  let f := applyTriangleFlips (caseCFlip θ t) (caseCBaseLabel θ t f')
  have hcast_n : ((2 * θ + t - 1 : ℕ) : ℤ) = 2 * (θ : ℤ) + (t : ℤ) - 1 := by omega
  have hf'_max' : ∀ u v, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ (Fintype.card (Fin t × Fin 3) : ℤ) - 2 := by
    intro u v hadj; have h := hf'_max hadj; simp at h ⊢; omega
  refine ⟨f, caseC_labeling_is_gdl hθ_lo hθ_hi ht hf'_gdl hf'_max', ?_, ?_⟩
  · rintro ⟨j, a⟩ ⟨k, b⟩ hadj
    rw [hcast_n]
    rw [Digraph.disjointCopies_adj] at hadj
    rcases hadj with ⟨rfl, hab⟩
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseC_eq_bucket hθ f' hab]
    have hv := caseCArcBucket_valid hθ ht j a
    have hb := caseCBucketValue_bounds hθ_lo hθ_hi ht hf'_max' _ hv
    generalize hbk : caseCArcBucket θ t j a = b at hv hb ⊢
    cases b <;> simp only at hv hb <;> omega
  · rintro ⟨j₁, a₁⟩ ⟨k₁, b₁⟩ ⟨j₂, a₂⟩ ⟨k₂, b₂⟩ hadj₁ hadj₂ hm₁ hm₂
    rw [hcast_n] at hm₁ hm₂
    rw [Digraph.disjointCopies_adj] at hadj₁ hadj₂
    rcases hadj₁ with ⟨rfl, hab₁⟩
    rcases hadj₂ with ⟨rfl, hab₂⟩
    rw [arcMagnitude_apply, ← diffLabel_apply,
      diffLabel_caseC_eq_bucket hθ f' hab₁] at hm₁
    rw [arcMagnitude_apply, ← diffLabel_apply,
      diffLabel_caseC_eq_bucket hθ f' hab₂] at hm₂
    simp only at hm₁ hm₂
    have h_is_big1 : ∀ (j : Fin (2 * θ + t - 1)) (a : Fin 3),
        |caseCBucketValue θ t f' (caseCArcBucket θ t j a)| = 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 →
        caseCArcBucket θ t j a = .big01 1 := by
      intro j a hm
      have hv := caseCArcBucket_valid hθ ht j a
      have hb := caseCBucketValue_bounds hθ_lo hθ_hi ht hf'_max' _ hv
      generalize hbk : caseCArcBucket θ t j a = b at hm hv hb
      cases b with
      | big01 idx =>
        by_contra hidx
        have hidx' : idx ≠ 1 := fun h ↦ hidx (congrArg CaseCDBucket.big01 h)
        exact absurd hm (caseCBucketValue_big01_not_one hθ f' hidx').2
      | _ => simp only at hv hb; omega
    have hm₁' : |caseCBucketValue θ t f' (caseCArcBucket θ t j₁ a₁)| =
        6 * (θ : ℤ) + 3 * (t : ℤ) - 5 := by omega
    have hm₂' : |caseCBucketValue θ t f' (caseCArcBucket θ t j₂ a₂)| =
        6 * (θ : ℤ) + 3 * (t : ℤ) - 5 := by omega
    rcases caseCArcBucket_inj ((h_is_big1 j₁ a₁ hm₁').trans (h_is_big1 j₂ a₂ hm₂').symm) with
      ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [Digraph.directedCycle_adj] at hab₁ hab₂
    rcases fin3_cases a₁ with rfl | rfl | rfl <;>
      rcases fin3_cases b₁ with rfl | rfl | rfl <;>
      rcases fin3_cases b₂ with rfl | rfl | rfl <;> simp at hab₁ hab₂ ⊢

private def skipTwoIndex (N : ℕ) (j : Fin (N - 1)) : Fin N :=
  if h : j.1 < 2 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩

private def caseCDInsertC4Label (θ t : ℕ) (fl : Bool)
    (f : Fin (2 * θ + t - 1) × Fin 3 → ℤ) :
    Fin 4 ⊕ (Fin (2 * θ + t - 2) × Fin 3) → ℤ
  | .inl 0 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
  | .inl 1 => if fl then 2 * (θ : ℤ) + 1 else 3
  | .inl 2 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
  | .inl 3 => if fl then 3 else 2 * (θ : ℤ) + 1
  | .inr (j, a) => f (skipTwoIndex (2 * θ + t - 1) j, a)

/-- Shared Lemma 8 (`Gracefull2019.tex`, lines 840–845) `\overrightarrow{C_4}` insertion
operator for Cases C and D: replaces `T_3` (`j = 2`) by `\overrightarrow{C_4}` with new vertex
label `6θ + 3t - 2 = 3(n - 1) + 4`, reversing `\overrightarrow{C_4}` when `fl = true` so the
new arc of magnitude `6θ + 3t - 5` always opposes `T_2`'s big difference label. -/
theorem caseCD_insertC4_gdl {θ t : ℕ} (hθ : 5 ≤ θ) (ht : 2 ≤ t) (fl : Bool)
    {f : Fin (2 * θ + t - 1) × Fin 3 → ℤ}
    (hf_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t - 1)) (Digraph.directedCycle 3)) f)
    (hf_t3 : ∀ a : Fin 3, f (⟨2, by omega⟩, a) =
      match a with
      | 0 => 3
      | 1 => if fl then 2 * (θ : ℤ) + 1 else 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
      | 2 => if fl then 6 * (θ : ℤ) + 3 * (t : ℤ) - 4 else 2 * (θ : ℤ) + 1)
    (hf_rest : ∀ (j : Fin (2 * θ + t - 1)) (a b : Fin 3), j.1 ≠ 2 →
      (Digraph.directedCycle 3).Adj a b →
      diffLabel f (j, a) (j, b) ≠
        (if fl then 6 * (θ : ℤ) + 3 * (t : ℤ) - 5 else -(6 * (θ : ℤ) + 3 * (t : ℤ) - 5)) ∧
      |diffLabel f (j, a) (j, b)| ≠ 4 * (θ : ℤ) + 3 * (t : ℤ) - 3) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin (2 * θ + t - 2)) (Digraph.directedCycle 3))) := by
  let g := caseCDInsertC4Label θ t fl f
  have hcard : (Fintype.card (Fin 4 ⊕ (Fin (2 * θ + t - 2) × Fin 3)) : ℤ) =
      6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by
    simp; omega
  have hcard_f : (Fintype.card (Fin (2 * θ + t - 1) × Fin 3) : ℤ) =
      6 * (θ : ℤ) + 3 * (t : ℤ) - 3 := by
    simp; omega
  refine ⟨g, ?_, ?_⟩
  · apply bijOn_Icc_of_surjOn
    · intro v _
      rw [Set.mem_Icc, hcard]
      rcases v with v4 | ⟨j, a⟩
      · rcases fin4_cases v4 with rfl | rfl | rfl | rfl <;>
          dsimp [g, caseCDInsertC4Label] <;> omega
      · dsimp [g, caseCDInsertC4Label]
        have hm := hf_gdl.1.1 (Set.mem_univ (skipTwoIndex (2 * θ + t - 1) j, a))
        rw [Set.mem_Icc, hcard_f] at hm; omega
    · intro z hz
      rw [Set.mem_Icc, hcard] at hz
      by_cases hztop : z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
      · subst hztop; exact ⟨.inl 0, Set.mem_univ _, rfl⟩
      · have hz_f : z ∈ Set.Icc 1 (Fintype.card (Fin (2 * θ + t - 1) × Fin 3) : ℤ) := by
          rw [Set.mem_Icc, hcard_f]; omega
        obtain ⟨⟨⟨j, hj⟩, a⟩, _, hfa⟩ := hf_gdl.1.2.2 hz_f
        by_cases hj2 : j = 2
        · subst hj2
          have hfin : (⟨2, hj⟩ : Fin (2 * θ + t - 1)) = ⟨2, by omega⟩ := rfl
          rw [hfin, hf_t3 a] at hfa
          rcases fin3_cases a with rfl | rfl | rfl <;> dsimp only at hfa
          · exact ⟨.inl (if fl then 3 else 1), Set.mem_univ _, by
              cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] at hfa ⊢ <;>
                dsimp [g, caseCDInsertC4Label] <;> omega⟩
          · exact ⟨.inl (if fl then 1 else 2), Set.mem_univ _, by
              cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] at hfa ⊢ <;>
                dsimp [g, caseCDInsertC4Label] <;> omega⟩
          · exact ⟨.inl (if fl then 2 else 3), Set.mem_univ _, by
              cases fl <;> simp only [Bool.false_eq_true, eq_self, ↓reduceIte] at hfa ⊢ <;>
                dsimp [g, caseCDInsertC4Label] <;> omega⟩
        · have hlen : 2 ≤ 2 * θ + t - 2 := by omega
          let j' : Fin (2 * θ + t - 2) :=
            if hlt : j < 2 then ⟨j, by omega⟩ else ⟨j - 1, by omega⟩
          have hj'_val : j'.1 = if j < 2 then j else j - 1 := by
            dsimp [j']; split_ifs <;> rfl
          have hskip : skipTwoIndex (2 * θ + t - 1) j' = ⟨j, hj⟩ := by
            ext; simp only [skipTwoIndex]
            split_ifs <;> dsimp only <;> rw [hj'_val] at * <;> split_ifs at * <;> omega
          exact ⟨.inr (j', a), Set.mem_univ _, by
            dsimp [g, caseCDInsertC4Label]
            rw [hskip, hfa]⟩
  · intro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hdiff
    rcases u₁ with u₁ | ⟨j₁, a₁⟩ <;> rcases v₁ with v₁ | ⟨k₁, b₁⟩ <;>
      rcases u₂ with u₂ | ⟨j₂, a₂⟩ <;> rcases v₂ with v₂ | ⟨k₂, b₂⟩
    all_goals
      try exact False.elim (Digraph.sum_adj_inl_inr _ _ _ _ hadj₁)
      try exact False.elim (Digraph.sum_adj_inr_inl _ _ _ _ hadj₁)
      try exact False.elim (Digraph.sum_adj_inl_inr _ _ _ _ hadj₂)
      try exact False.elim (Digraph.sum_adj_inr_inl _ _ _ _ hadj₂)
    · rw [Digraph.sum_adj_inl_inl, Digraph.directedCycle_adj] at hadj₁ hadj₂
      rcases fin4_cases u₁ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v₁ with rfl | rfl | rfl | rfl <;>
        (try exact False.elim (by revert hadj₁; decide)) <;>
        rcases fin4_cases u₂ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v₂ with rfl | rfl | rfl | rfl <;>
        (try exact False.elim (by revert hadj₂; decide)) <;>
        simp only [diffLabel_apply, g, caseCDInsertC4Label] at hdiff <;>
        (try split_ifs at hdiff) <;>
        first | exact ⟨rfl, rfl⟩ | omega
    · rw [Digraph.sum_adj_inl_inl, Digraph.directedCycle_adj] at hadj₁
      rw [Digraph.sum_adj_inr_inr, Digraph.disjointCopies_adj] at hadj₂
      rcases hadj₂ with ⟨rfl, hab₂⟩
      let s₂ := skipTwoIndex (2 * θ + t - 1) j₂
      have hs₂_ne : s₂.1 ≠ 2 := by
        dsimp [s₂]; simp only [skipTwoIndex]; split_ifs <;> dsimp only <;> omega
      rcases hf_rest s₂ a₂ b₂ hs₂_ne hab₂ with ⟨hrest1, hrest2⟩
      simp only [diffLabel_apply] at hrest1 hrest2
      have hd₂ : diffLabel g (.inr (j₂, a₂)) (.inr (j₂, b₂)) = diffLabel f (s₂, a₂) (s₂, b₂) := rfl
      rw [hd₂] at hdiff
      rcases fin4_cases u₁ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v₁ with rfl | rfl | rfl | rfl <;>
        (try exact False.elim (by revert hadj₁; decide)) <;>
        simp only [diffLabel_apply, g, caseCDInsertC4Label] at hdiff
      · rcases abs_cases (f (s₂, b₂) - f (s₂, a₂)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
          rw [habs] at hrest2 <;> split_ifs at hdiff hrest1 <;> omega
      · cases hfl : fl
        · have h_t3 : diffLabel f (⟨2, by omega⟩, 0) (⟨2, by omega⟩, 1) =
              (6 * (θ : ℤ) + 3 * (t : ℤ) - 4) - 3 := by
            simp only [diffLabel_apply, hf_t3, hfl]; simp
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, ← h_t3] at hdiff
          have hpq := hf_gdl.2
            (by rw [Digraph.disjointCopies_adj]
                exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
            (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₂⟩) hdiff
          exact absurd (congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.1.1) hpq.1) hs₂_ne.symm
        · have h_t3 : diffLabel f (⟨2, by omega⟩, 1) (⟨2, by omega⟩, 2) =
              (6 * (θ : ℤ) + 3 * (t : ℤ) - 4) - (2 * (θ : ℤ) + 1) := by
            simp only [diffLabel_apply, hf_t3, hfl]; simp
          simp only [hfl, ↓reduceIte, ← h_t3] at hdiff
          have hpq := hf_gdl.2
            (by rw [Digraph.disjointCopies_adj]
                exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
            (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₂⟩) hdiff
          exact absurd (congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.1.1) hpq.1) hs₂_ne.symm
      · cases hfl : fl
        · have h_t3 : diffLabel f (⟨2, by omega⟩, 1) (⟨2, by omega⟩, 2) =
              (2 * (θ : ℤ) + 1) - (6 * (θ : ℤ) + 3 * (t : ℤ) - 4) := by
            simp only [diffLabel_apply, hf_t3, hfl]; simp
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, ← h_t3] at hdiff
          have hpq := hf_gdl.2
            (by rw [Digraph.disjointCopies_adj]
                exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
            (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₂⟩) hdiff
          exact absurd (congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.1.1) hpq.1) hs₂_ne.symm
        · have h_t3 : diffLabel f (⟨2, by omega⟩, 2) (⟨2, by omega⟩, 0) =
              3 - (6 * (θ : ℤ) + 3 * (t : ℤ) - 4) := by
            simp only [diffLabel_apply, hf_t3, hfl]; simp
          simp only [hfl, ↓reduceIte, ← h_t3] at hdiff
          have hpq := hf_gdl.2
            (by rw [Digraph.disjointCopies_adj]
                exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
            (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₂⟩) hdiff
          exact absurd (congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.1.1) hpq.1) hs₂_ne.symm
      · rcases abs_cases (f (s₂, b₂) - f (s₂, a₂)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
          rw [habs] at hrest2 <;> split_ifs at hdiff hrest1 <;> omega
    · rw [Digraph.sum_adj_inr_inr, Digraph.disjointCopies_adj] at hadj₁
      rw [Digraph.sum_adj_inl_inl, Digraph.directedCycle_adj] at hadj₂
      rcases hadj₁ with ⟨rfl, hab₁⟩
      let s₁ := skipTwoIndex (2 * θ + t - 1) j₁
      have hs₁_ne : s₁.1 ≠ 2 := by
        dsimp [s₁]; simp only [skipTwoIndex]; split_ifs <;> dsimp only <;> omega
      rcases hf_rest s₁ a₁ b₁ hs₁_ne hab₁ with ⟨hrest1, hrest2⟩
      simp only [diffLabel_apply] at hrest1 hrest2
      have hd₁ : diffLabel g (.inr (j₁, a₁)) (.inr (j₁, b₁)) = diffLabel f (s₁, a₁) (s₁, b₁) := rfl
      rw [hd₁] at hdiff
      rcases fin4_cases u₂ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v₂ with rfl | rfl | rfl | rfl <;>
        (try exact False.elim (by revert hadj₂; decide)) <;>
        simp only [diffLabel_apply, g, caseCDInsertC4Label] at hdiff
      · rcases abs_cases (f (s₁, b₁) - f (s₁, a₁)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
          rw [habs] at hrest2 <;> split_ifs at hdiff hrest1 <;> omega
      · cases hfl : fl
        · have h_t3 : diffLabel f (⟨2, by omega⟩, 0) (⟨2, by omega⟩, 1) =
              (6 * (θ : ℤ) + 3 * (t : ℤ) - 4) - 3 := by
            simp only [diffLabel_apply, hf_t3, hfl]; simp
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, ← h_t3] at hdiff
          have hpq := hf_gdl.2
            (by rw [Digraph.disjointCopies_adj]
                exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
            (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₁⟩) hdiff.symm
          exact absurd (congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.1.1) hpq.1) hs₁_ne.symm
        · have h_t3 : diffLabel f (⟨2, by omega⟩, 1) (⟨2, by omega⟩, 2) =
              (6 * (θ : ℤ) + 3 * (t : ℤ) - 4) - (2 * (θ : ℤ) + 1) := by
            simp only [diffLabel_apply, hf_t3, hfl]; simp
          simp only [hfl, ↓reduceIte, ← h_t3] at hdiff
          have hpq := hf_gdl.2
            (by rw [Digraph.disjointCopies_adj]
                exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
            (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₁⟩) hdiff.symm
          exact absurd (congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.1.1) hpq.1) hs₁_ne.symm
      · cases hfl : fl
        · have h_t3 : diffLabel f (⟨2, by omega⟩, 1) (⟨2, by omega⟩, 2) =
              (2 * (θ : ℤ) + 1) - (6 * (θ : ℤ) + 3 * (t : ℤ) - 4) := by
            simp only [diffLabel_apply, hf_t3, hfl]; simp
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, ← h_t3] at hdiff
          have hpq := hf_gdl.2
            (by rw [Digraph.disjointCopies_adj]
                exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
            (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₁⟩) hdiff.symm
          exact absurd (congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.1.1) hpq.1) hs₁_ne.symm
        · have h_t3 : diffLabel f (⟨2, by omega⟩, 2) (⟨2, by omega⟩, 0) =
              3 - (6 * (θ : ℤ) + 3 * (t : ℤ) - 4) := by
            simp only [diffLabel_apply, hf_t3, hfl]; simp
          simp only [hfl, ↓reduceIte, ← h_t3] at hdiff
          have hpq := hf_gdl.2
            (by rw [Digraph.disjointCopies_adj]
                exact ⟨rfl, by rw [Digraph.directedCycle_adj]; dsimp only; decide⟩)
            (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₁⟩) hdiff.symm
          exact absurd (congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.1.1) hpq.1) hs₁_ne.symm
      · rcases abs_cases (f (s₁, b₁) - f (s₁, a₁)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
          rw [habs] at hrest2 <;> split_ifs at hdiff hrest1 <;> omega
    · rw [Digraph.sum_adj_inr_inr, Digraph.disjointCopies_adj] at hadj₁ hadj₂
      rcases hadj₁ with ⟨rfl, hab₁⟩
      rcases hadj₂ with ⟨rfl, hab₂⟩
      let s₁ := skipTwoIndex (2 * θ + t - 1) j₁
      let s₂ := skipTwoIndex (2 * θ + t - 1) j₂
      have hpq := hf_gdl.2
        (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₁⟩)
        (by rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab₂⟩) hdiff
      have hs_eq : s₁.1 = s₂.1 :=
        congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.1.1) hpq.1
      have hj_eq : j₁ = j₂ := by
        ext; dsimp [s₁, s₂] at hs_eq; simp only [skipTwoIndex] at hs_eq
        split_ifs at hs_eq <;> dsimp only at hs_eq <;> omega
      subst hj_eq
      have ha_eq : a₁ = a₂ := congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.2) hpq.1
      have hb_eq : b₁ = b₂ := congrArg (fun x : Fin (2 * θ + t - 1) × Fin 3 ↦ x.2) hpq.2
      subst ha_eq; subst hb_eq; exact ⟨rfl, rfl⟩

/-- Lemma 8 (`Gracefull2019.tex`, lines 840–845), **Case C**:
`\overrightarrow{C_4} + n\overrightarrow{C_3}` admits a graceful difference labeling when
`n + 1 = 2θ + t - 1` falls in Case C (`θ ∈ {3t - 1, 3t}`). -/
theorem caseC_exists_c4_labeling {θ t : ℕ}
    (hθ_lo : 3 * t - 1 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    (hind : HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) (3 * (t : ℤ) - 2)) :
    HasGracefulDifferenceLabeling
      ((Digraph.directedCycle 4).sum
        (Digraph.disjointCopies (Fin (2 * θ + t - 2)) (Digraph.directedCycle 3))) := by
  have hθ : 5 ≤ θ := by omega
  have hθ_lo' : 3 * (t : ℤ) - 1 ≤ (θ : ℤ) := by omega
  have hθ_hi' : (θ : ℤ) ≤ 3 * (t : ℤ) := by omega
  have ht' : (2 : ℤ) ≤ (t : ℤ) := by omega
  obtain ⟨f', hf'_gdl, hf'_max, _⟩ := hind
  let f := applyTriangleFlips (caseCFlip θ t) (caseCBaseLabel θ t f')
  have hf'_max' : ∀ u v, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj u v →
      arcMagnitude f' u v ≤ (Fintype.card (Fin t × Fin 3) : ℤ) - 2 := by
    intro u v hadj; have h := hf'_max hadj; simp at h ⊢; omega
  refine caseCD_insertC4_gdl hθ ht (caseCDFlip01 θ t (θ - 1))
    (caseC_labeling_is_gdl hθ_lo hθ_hi ht hf'_gdl hf'_max') ?_ ?_
  · intro a
    have hfl : caseCFlip θ t ⟨2, by omega⟩ = caseCDFlip01 θ t (θ - 1) := by simp [caseCFlip]
    have hlt2 : (2 : ℕ) < 2 * θ - 1 := by omega
    have hne0 : (2 : ℕ) ≠ 0 := by decide
    have hne1 : (2 : ℕ) ≠ 1 := by decide
    cases hfl' : caseCDFlip01 θ t (θ - 1) <;> rcases fin3_cases a with rfl | rfl | rfl <;>
      simp only [applyTriangleFlips_def, flipTriangle_def, hfl, hfl'] <;>
      dsimp only [caseCBaseLabel] <;>
      simp only [hlt2, hne0, hne1, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, eq_self] <;>
      omega
  · intro j a b hj2 hab
    rw [diffLabel_caseC_eq_bucket hθ f' hab]
    have hv := caseCArcBucket_valid hθ ht j a
    have hb := caseCBucketValue_bounds hθ_lo hθ_hi ht hf'_max' _ hv
    generalize hbk : caseCArcBucket θ t j a = bkt at hv hb
    cases bkt with
    | big01 idx =>
      rcases fin4_cases idx with rfl | rfl | rfl | rfl
      · dsimp [caseCBucketValue]; split_ifs <;> refine ⟨by omega, ?_⟩ <;>
          (intro h; rw [abs_eq (by omega)] at h; omega)
      · dsimp [caseCBucketValue]; split_ifs <;> refine ⟨by omega, ?_⟩ <;>
          (intro h; rw [abs_eq (by omega)] at h; omega)
      · exfalso
        let a₂ : Fin 3 := if caseCFlip θ t ⟨2, by omega⟩ then 2 else 0
        have h_t3 : caseCArcBucket θ t ⟨2, by omega⟩ a₂ = .big01 2 := by
          dsimp [caseCArcBucket, a₂]; split_ifs <;> rfl
        exact hj2 (congrArg Fin.val (caseCArcBucket_inj (hbk.trans h_t3.symm)).1)
      · dsimp [caseCBucketValue]; split_ifs <;> refine ⟨by omega, ?_⟩ <;>
          (intro h; rw [abs_eq (by omega)] at h; omega)
    | pairB i s =>
      dsimp only at hv hb
      refine ⟨?_, ?_⟩
      · rw [abs_le] at hb; split_ifs <;> omega
      · intro h; rw [abs_eq (by omega)] at h
        dsimp [caseCBucketValue] at h; simp only [signedPairBig_def, pairBig_def] at h
        split_ifs at h <;> omega
    | med1 idx =>
      rcases fin2_cases idx with rfl | rfl <;>
        dsimp [caseCBucketValue] <;> split_ifs <;> refine ⟨by omega, ?_⟩ <;>
        (intro h; rw [abs_eq (by omega)] at h; omega)
    | _ =>
      dsimp only at hv hb
      refine ⟨?_, by omega⟩
      rw [abs_le] at hb; split_ifs <;> omega
end CaseCMain

end Papers.arxiv_1908_11300
