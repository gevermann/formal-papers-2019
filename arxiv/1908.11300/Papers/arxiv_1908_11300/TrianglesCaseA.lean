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

public import Papers.arxiv_1908_11300.TrianglePairs

/-!
# Inductive Triangle Labeling: Case A (Lemma 7)

This module formalizes **Case A** (`n = 2θ + t`, `θ ∈ {3t - 2, 3t - 1, 3t}`, `t ≥ 2`) of Lemma 7
(`Gracefull2019.tex`, lines 388–535, Tables 1–2):
1. `caseABaseLabel`: Table 1 vertex labeling on `T_1, …, T_{2θ}` extended by `f'(v) + 3θ` on
   `T_{2θ+1}, …, T_{2θ+t}`, proved bijective onto `{1, …, 6θ + 3t}` (`caseABaseLabel_bijOn`).
2. `caseABFlip01`, `caseAFlipTail`, and `caseAFlip`: paired triangle conflict resolution on
   `\pi_2, …, \pi_\theta` combined with flipping `\pi_0, \pi_1` when a big difference label of
   `\pi_2, …, \pi_\theta` collides with an unflipped medium difference label of `\pi_0`, and
   flipping `T_{2θ+1}, …, T_{2θ+t}` when `\theta = 3t - 2` and `f'` achieves magnitude `3t - 2`.
3. `caseA_exists_bounded_labeling`: proves that the resulting vertex labeling is a bounded
   graceful difference labeling for `n\overrightarrow{C_3}` with upper bound `3n - 2` and at most
   one arc achieving magnitude `3n - 2`.
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

open Function

section SurjBijHelper

/-- Any map between finite types of equal cardinality that is surjective onto `Set.Icc 1 card` is
bijective onto `Set.Icc 1 card`. -/
theorem bijOn_Icc_of_surjOn {α : Type*} [Fintype α] {f : α → ℤ}
    (hmaps : Set.MapsTo f Set.univ (Set.Icc 1 (Fintype.card α : ℤ)))
    (hsurj : Set.SurjOn f Set.univ (Set.Icc 1 (Fintype.card α : ℤ))) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card α : ℤ)) := by
  let I : Finset ℤ := Finset.Icc 1 (Fintype.card α : ℤ)
  have hcard : I.card = Fintype.card α := by
    simp only [I, Int.card_Icc]
    omega
  have hsurj_fin : ∀ y ∈ I, ∃ x ∈ (Finset.univ : Finset α), f x = y := by
    intro y hy
    rcases hsurj (Finset.mem_Icc.mp hy) with ⟨x, _, rfl⟩
    exact ⟨x, Finset.mem_univ x, rfl⟩
  have hinj_fin := Finset.injOn_of_surjOn_of_card_le
    (s := (Finset.univ : Finset α)) (t := I) (f := f)
    (fun x _ ↦ Finset.mem_Icc.mpr (hmaps (Set.mem_univ x)))
    hsurj_fin (by simp [hcard])
  exact ⟨hmaps, fun x _ y _ hxy ↦ hinj_fin (Finset.mem_univ x) (Finset.mem_univ y) hxy, hsurj⟩

end SurjBijHelper

section CaseAVertexLabeling

/-- Table 1 (`Gracefull2019.tex`, lines 393–414) vertex labeling for Case A (`n = 2θ + t`) on
`Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3)`, using `f'` shifted by `3θ`
on the last `t` triangles. -/
def caseABaseLabel (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) (p : Fin (2 * θ + t) × Fin 3) : ℤ :=
  let j := p.1.1
  let a := p.2
  if hj : j < 2 * θ then
    match a with
    | 0 => (j : ℤ) + 1
    | 1 =>
      if j = 0 then 2 * (θ : ℤ) + 1
      else if j = 1 then 6 * (θ : ℤ) + 3 * (t : ℤ)
      else if j = 2 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 1
      else if j = 3 then 4 * (θ : ℤ) + 3 * (t : ℤ) - 1
      else if j % 2 = 0 then
        2 * (θ : ℤ) + ((j / 2 + 1 : ℕ) : ℤ)
      else
        6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * ((j / 2 + 1 : ℕ) : ℤ) + 1
    | 2 =>
      if j = 0 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 3
      else if j = 1 then 4 * (θ : ℤ) + 3 * (t : ℤ)
      else if j = 2 then 2 * (θ : ℤ) + 2
      else if j = 3 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
      else if j % 2 = 0 then
        6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * ((j / 2 + 1 : ℕ) : ℤ) + 2
      else
        4 * (θ : ℤ) + 3 * (t : ℤ) - ((j / 2 + 1 : ℕ) : ℤ) + 1
  else
    f' (⟨j - 2 * θ, by omega⟩, a) + 3 * (θ : ℤ)

/-- Definitional unfolding of `caseABaseLabel`. -/
lemma caseABaseLabel_def (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) (p : Fin (2 * θ + t) × Fin 3) :
    caseABaseLabel θ t f' p =
      let j := p.1.1
      let a := p.2
      if hj : j < 2 * θ then
        match a with
        | 0 => (j : ℤ) + 1
        | 1 =>
          if j = 0 then 2 * (θ : ℤ) + 1
          else if j = 1 then 6 * (θ : ℤ) + 3 * (t : ℤ)
          else if j = 2 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 1
          else if j = 3 then 4 * (θ : ℤ) + 3 * (t : ℤ) - 1
          else if j % 2 = 0 then
            2 * (θ : ℤ) + ((j / 2 + 1 : ℕ) : ℤ)
          else
            6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * ((j / 2 + 1 : ℕ) : ℤ) + 1
        | 2 =>
          if j = 0 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 3
          else if j = 1 then 4 * (θ : ℤ) + 3 * (t : ℤ)
          else if j = 2 then 2 * (θ : ℤ) + 2
          else if j = 3 then 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
          else if j % 2 = 0 then
            6 * (θ : ℤ) + 3 * (t : ℤ) - 2 * ((j / 2 + 1 : ℕ) : ℤ) + 2
          else
            4 * (θ : ℤ) + 3 * (t : ℤ) - ((j / 2 + 1 : ℕ) : ℤ) + 1
      else
        f' (⟨j - 2 * θ, by omega⟩, a) + 3 * (θ : ℤ) := rfl

theorem caseABaseLabel_bijOn {θ t : ℕ} (hθ : 4 ≤ θ) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hbij' : Set.BijOn f' Set.univ (Set.Icc 1 (Fintype.card (Fin t × Fin 3) : ℤ))) :
    Set.BijOn (caseABaseLabel θ t f') Set.univ
      (Set.Icc 1 (Fintype.card (Fin (2 * θ + t) × Fin 3) : ℤ)) := by
  have hcard : (Fintype.card (Fin (2 * θ + t) × Fin 3) : ℤ) = 6 * (θ : ℤ) + 3 * (t : ℤ) := by
    simp; omega
  have hcard' : (Fintype.card (Fin t × Fin 3) : ℤ) = 3 * (t : ℤ) := by
    simp; omega
  apply bijOn_Icc_of_surjOn
  · rintro ⟨⟨j, hj_lt⟩, a⟩ _
    rw [Set.mem_Icc, hcard]
    by_cases hj : j < 2 * θ
    · fin_cases a <;> dsimp [caseABaseLabel] <;> split_ifs <;> omega
    · dsimp [caseABaseLabel]
      rw [dite_eq_right (fun h ↦ absurd h hj)]
      have hmem := hbij'.1 (Set.mem_univ (⟨j - 2 * θ, by omega⟩, a))
      rw [Set.mem_Icc, hcard'] at hmem
      omega
  · intro z hz
    rw [Set.mem_Icc, hcard] at hz
    refine ⟨?_, Set.mem_univ _, ?_⟩
    · by_cases hz1 : z ≤ 2 * (θ : ℤ)
      · exact (⟨(z - 1).toNat, by omega⟩, 0)
      · by_cases hz2 : z ≤ 3 * (θ : ℤ)
        · if z = 2 * (θ : ℤ) + 1 then exact (⟨0, by omega⟩, 1)
          else if z = 2 * (θ : ℤ) + 2 then exact (⟨2, by omega⟩, 2)
          else exact (⟨2 * (z - 2 * (θ : ℤ)).toNat - 2, by omega⟩, 1)
        · by_cases hz3 : z ≤ 3 * (θ : ℤ) + 3 * (t : ℤ)
          · have hmem : z - 3 * (θ : ℤ) ∈ Set.Icc 1 (Fintype.card (Fin t × Fin 3) : ℤ) := by
              rw [Set.mem_Icc, hcard']; omega
            let p' := Classical.choose (hbij'.2.2 hmem)
            exact (⟨2 * θ + p'.1.1, by omega⟩, p'.2)
          · by_cases hz4 : z ≤ 4 * (θ : ℤ) + 3 * (t : ℤ)
            · if z = 4 * (θ : ℤ) + 3 * (t : ℤ) - 1 then exact (⟨3, by omega⟩, 1)
              else exact (⟨2 * (4 * (θ : ℤ) + 3 * (t : ℤ) + 1 - z).toNat - 1, by omega⟩, 2)
            · if z = 6 * (θ : ℤ) + 3 * (t : ℤ) then exact (⟨1, by omega⟩, 1)
              else if z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 1 then exact (⟨2, by omega⟩, 1)
              else if z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 then exact (⟨3, by omega⟩, 2)
              else if z = 6 * (θ : ℤ) + 3 * (t : ℤ) - 3 then exact (⟨0, by omega⟩, 2)
              else if ((6 * (θ : ℤ) + 3 * (t : ℤ) - z).toNat) % 2 = 0 then
                exact (⟨2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 2 - z).toNat / 2) - 2, by omega⟩, 2)
              else
                exact (⟨2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 1 - z).toNat / 2) - 1, by omega⟩, 1)
    · split_ifs with hz1 hz2 h1 h2 hz3 hz4 h4 h60 h61 h62 h63 heven
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · have hmem : z - 3 * (θ : ℤ) ∈ Set.Icc 1 (Fintype.card (Fin t × Fin 3) : ℤ) := by
          rw [Set.mem_Icc, hcard']; omega
        let p' := Classical.choose (hbij'.2.2 hmem)
        have hp' : f' p' = z - 3 * (θ : ℤ) := (Classical.choose_spec (hbij'.2.2 hmem)).2
        have hp'_lt : p'.1.1 < t := p'.1.2
        dsimp [caseABaseLabel]
        rw [dite_eq_right (fun h ↦ by omega)]
        have hidx : (⟨2 * θ + p'.1.1 - 2 * θ, by omega⟩ : Fin t) = p'.1 := by
          ext; dsimp; omega
        rw [hidx, hp']; ring
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · dsimp [caseABaseLabel]; split_ifs <;> omega
      · dsimp [caseABaseLabel]
        have h0 : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 2 - z).toNat / 2) - 2 ≠ 0 := by omega
        have h1 : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 2 - z).toNat / 2) - 2 ≠ 1 := by omega
        have h2 : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 2 - z).toNat / 2) - 2 ≠ 2 := by omega
        have h3 : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 2 - z).toNat / 2) - 2 ≠ 3 := by omega
        have hlt : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 2 - z).toNat / 2) - 2 < 2 * θ := by omega
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_left hlt]
        split_ifs <;> omega
      · dsimp [caseABaseLabel]
        have h0 : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 1 - z).toNat / 2) - 1 ≠ 0 := by omega
        have h1 : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 1 - z).toNat / 2) - 1 ≠ 1 := by omega
        have h2 : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 1 - z).toNat / 2) - 1 ≠ 2 := by omega
        have h3 : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 1 - z).toNat / 2) - 1 ≠ 3 := by omega
        have hlt : 2 * ((6 * (θ : ℤ) + 3 * (t : ℤ) + 1 - z).toNat / 2) - 1 < 2 * θ := by omega
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dite_eq_left hlt]
        split_ifs <;> omega

end CaseAVertexLabeling

section CaseADifferenceLabels

theorem triArcDiff_caseA_zero {θ t : ℕ} (hθ : 4 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseABaseLabel θ t f' (⟨0, by omega⟩, c)) a =
      match a with
      | 0 => 2 * (θ : ℤ)
      | 1 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 4
      | 2 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 4) := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseABaseLabel] <;> split_ifs <;> omega

theorem triArcDiff_caseA_one {θ t : ℕ} (hθ : 4 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseABaseLabel θ t f' (⟨1, by omega⟩, c)) a =
      match a with
      | 0 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
      | 1 => -2 * (θ : ℤ)
      | 2 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 2) := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseABaseLabel] <;> split_ifs <;> omega

theorem triArcDiff_caseA_two {θ t : ℕ} (hθ : 4 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseABaseLabel θ t f' (⟨2, by omega⟩, c)) a =
      match a with
      | 0 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
      | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 3)
      | 2 => -(2 * (θ : ℤ) - 1) := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseABaseLabel] <;> split_ifs <;> omega

theorem triArcDiff_caseA_three {θ t : ℕ} (hθ : 4 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseABaseLabel θ t f' (⟨3, by omega⟩, c)) a =
      match a with
      | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 5
      | 1 => 2 * (θ : ℤ) - 1
      | 2 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 6) := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseABaseLabel] <;> split_ifs <;> omega

theorem triArcDiff_caseA_pair_first {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    {i : ℕ} (hi3 : 3 ≤ i) (hiθ : i ≤ θ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseABaseLabel θ t f' (⟨2 * i - 1, by omega⟩, c)) a =
      match a with
      | 0 => pairBig (6 * θ + 3 * t + 1) i false
      | 1 => pairSmall (2 * θ) i false
      | 2 => pairMed (2 * θ) (6 * θ + 3 * t + 1) i false := by
  fin_cases a <;> simp only [triArcDiff_def, pairSmall_def, pairMed_def, pairBig_def] <;>
    dsimp [caseABaseLabel] <;> split_ifs <;> omega

theorem triArcDiff_caseA_pair_second {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    {i : ℕ} (hi2 : 2 ≤ i) (hiθ : i < θ) (a : Fin 3) :
    triArcDiff (fun c ↦ caseABaseLabel θ t f' (⟨2 * i, by omega⟩, c)) a =
      match a with
      | 0 => pairSmall (2 * θ) i true
      | 1 => pairMed (2 * θ) (6 * θ + 3 * t + 1) i true
      | 2 => pairBig (6 * θ + 3 * t + 1) i true := by
  fin_cases a <;> simp only [triArcDiff_def, pairSmall_def, pairMed_def, pairBig_def] <;>
    dsimp [caseABaseLabel] <;> split_ifs <;> omega

theorem triArcDiff_caseA_tail {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    (m : Fin t) (a : Fin 3) :
    triArcDiff (fun c ↦ caseABaseLabel θ t f' (⟨2 * θ + m.1, by omega⟩, c)) a =
      triArcDiff (fun c ↦ f' (m, c)) a := by
  fin_cases a <;> simp only [triArcDiff_def] <;> dsimp [caseABaseLabel] <;> split_ifs <;>
    try (have hidx : (⟨2 * θ + m.1 - 2 * θ, by omega⟩ : Fin t) = m := by ext; dsimp; omega
         rw [hidx])
  all_goals omega

end CaseADifferenceLabels

section CaseAFlip

/-- Flip indicator for `\pi_0 = (T_1, T_2)` and `\pi_1 = (T_3, T_4)` in Cases A and B:
flip both `\pi_0` and `\pi_1` iff some pair `\pi_i` (`2 ≤ i ≤ N`) has a big difference label
colliding with an unflipped medium difference label of `\pi_1`
(`4θ + 3t - 5` or `-(4θ + 3t - 3)`). -/
def caseABFlip01 (θ t N : ℕ) : Bool :=
  (List.range (N + 1)).any fun i ↦
    let x := pairFlip (2 * θ) i
    decide (2 ≤ i) &&
      ((signedPairBig (6 * θ + 3 * t + 1) i false x == 4 * (θ : ℤ) + 3 * (t : ℤ) - 5) ||
       (signedPairBig (6 * θ + 3 * t + 1) i true x == 4 * (θ : ℤ) + 3 * (t : ℤ) - 5) ||
       (signedPairBig (6 * θ + 3 * t + 1) i false x == -(4 * (θ : ℤ) + 3 * (t : ℤ) - 3)) ||
       (signedPairBig (6 * θ + 3 * t + 1) i true x == -(4 * (θ : ℤ) + 3 * (t : ℤ) - 3)))

private theorem caseABFlip01_eq_true_iff {θ t N : ℕ} :
    caseABFlip01 θ t N = true ↔
      ∃ i, 2 ≤ i ∧ i ≤ N ∧
        let x := pairFlip (2 * θ) i
        (signedPairBig (6 * θ + 3 * t + 1) i false x = 4 * (θ : ℤ) + 3 * (t : ℤ) - 5 ∨
         signedPairBig (6 * θ + 3 * t + 1) i true x = 4 * (θ : ℤ) + 3 * (t : ℤ) - 5 ∨
         signedPairBig (6 * θ + 3 * t + 1) i false x = -(4 * (θ : ℤ) + 3 * (t : ℤ) - 3) ∨
         signedPairBig (6 * θ + 3 * t + 1) i true x = -(4 * (θ : ℤ) + 3 * (t : ℤ) - 3)) := by
  simp only [caseABFlip01, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq]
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

/-- No big difference label of `\pi_i` (`2 ≤ i ≤ N`) collides with either medium difference
label of `\pi_0` after applying `caseABFlip01 θ t N`, because their parities differ. -/
theorem caseAB_no_pi0_med_collision {θ t N i : ℕ} (side y : Bool) :
    signedPairBig (6 * θ + 3 * t + 1) i side (pairFlip (2 * θ) i) ≠
      let v : ℤ := if y then 4 * (θ : ℤ) + 3 * (t : ℤ) - 4 else -(4 * (θ : ℤ) + 3 * (t : ℤ) - 2)
      if caseABFlip01 θ t N then -v else v := by
  dsimp only [signedPairBig_def, pairBig_def]
  push_cast
  cases side <;> cases y <;> split_ifs <;> omega

/-- No big difference label of `\pi_i` (`2 ≤ i ≤ N`) collides with either medium difference
label of `\pi_1 = (T_3, T_4)` in Cases A and B after applying `caseABFlip01 θ t N`. -/
theorem caseAB_no_pi1_med_collision {θ t N i : ℕ}
    (hθ_lo : 3 * t - 2 ≤ θ) (hθ_hi : θ ≤ 3 * t + 1) (ht : 2 ≤ t)
    (hi2 : 2 ≤ i) (hiN : i ≤ N) (hN : N ≤ θ) (side y : Bool) :
    signedPairBig (6 * θ + 3 * t + 1) i side (pairFlip (2 * θ) i) ≠
      let v : ℤ := if y then 4 * (θ : ℤ) + 3 * (t : ℤ) - 5 else -(4 * (θ : ℤ) + 3 * (t : ℤ) - 3)
      if caseABFlip01 θ t N then -v else v := by
  have hθ : 4 ≤ θ := by omega
  have hiθ : i ≤ θ := le_trans hiN hN
  intro hcol
  dsimp only at hcol
  by_cases hfl : caseABFlip01 θ t N = true
  · rw [hfl] at hcol
    simp only [↓reduceIte] at hcol
    have hi_cases : 4 * i = 2 * θ + 2 ∨ 4 * i = 2 * θ + 4 ∨ 4 * i = 2 * θ + 6 := by
      simp only [signedPairBig_def, pairBig_def] at hcol
      cases side <;> cases y <;> split_ifs at hcol <;> omega
    have hpf := pairFlip_two_mul_theta_small hθ hi_cases
    by_cases h4 : 4 * i = 2 * θ + 4
    · have hpf' : pairFlip (2 * θ) i = true := hpf.trans (decide_eq_true h4)
      rw [hpf'] at hcol
      simp only [signedPairBig_def, pairBig_def] at hcol
      cases side <;> cases y <;> simp only [↓reduceIte, Bool.false_eq_true] at hcol <;> omega
    · have hpf' : pairFlip (2 * θ) i = false := hpf.trans (decide_eq_false h4)
      rw [hpf'] at hcol
      simp only [signedPairBig_def, pairBig_def] at hcol
      cases side <;> cases y <;> simp only [↓reduceIte, Bool.false_eq_true] at hcol <;> omega
  · have hfl' : caseABFlip01 θ t N = false := Bool.eq_false_iff.mpr hfl
    rw [hfl'] at hcol
    simp only [Bool.false_eq_true, ↓reduceIte] at hcol
    have htrue : caseABFlip01 θ t N = true := by
      refine caseABFlip01_eq_true_iff.mpr ⟨i, hi2, hiN, ?_⟩
      cases y <;> simp only [↓reduceIte, Bool.false_eq_true] at hcol
      · cases side
        · exact Or.inr (Or.inr (Or.inl hcol))
        · exact Or.inr (Or.inr (Or.inr hcol))
      · cases side
        · exact Or.inl hcol
        · exact Or.inr (Or.inl hcol)
    rw [hfl'] at htrue
    contradiction

/-- Tail flip bit for `T_{2θ}, …, T_{2θ+t-1}` when `θ = 3t - 2`: flips the tail together iff
its unflipped arc differences already hit the small label of `\pi_θ`. -/
def caseAFlipTail (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) : Bool :=
  decide (θ = 3 * t - 2 ∧
    ∃ (m : Fin t) (a : Fin 3),
      triArcDiff (fun c ↦ f' (m, c)) a =
        signedPairSmall (2 * θ) θ false (pairFlip (2 * θ) θ))

private theorem caseAFlipTail_iff {θ t : ℕ} {f' : Fin t × Fin 3 → ℤ} :
    caseAFlipTail θ t f' = true ↔
      θ = 3 * t - 2 ∧
        ∃ (m : Fin t) (a : Fin 3),
          triArcDiff (fun c ↦ f' (m, c)) a =
            signedPairSmall (2 * θ) θ false (pairFlip (2 * θ) θ) := by
  simp [caseAFlipTail]

/-- Triangle flip selector for Case A across prefix pairs, intermediate pairs `\pi_2, …, \pi_θ`,
and the shifted inductive tail. -/
def caseAFlip (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) (j : Fin (2 * θ + t)) : Bool :=
  if j.1 < 4 then caseABFlip01 θ t θ
  else if j.1 < 2 * θ then pairFlip (2 * θ) ((j.1 + 1) / 2)
  else caseAFlipTail θ t f'

/-- Definitional unfolding of `caseAFlip`. -/
lemma caseAFlip_def (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) (j : Fin (2 * θ + t)) :
    caseAFlip θ t f' j =
      if j.1 < 4 then caseABFlip01 θ t θ
      else if j.1 < 2 * θ then pairFlip (2 * θ) ((j.1 + 1) / 2)
      else caseAFlipTail θ t f' := rfl

end CaseAFlip

section CaseABuckets

/-- Arc-difference bucket classification for Cases A and B. -/
inductive CaseABBucket where
  | small01 (idx : Fin 4)
  | pairS (i : ℕ) (side : Bool)
  | med0 (idx : Fin 2)
  | med1 (side : Bool)
  | pairM (i : ℕ) (side : Bool)
  | big01 (idx : Fin 4)
  | pairB (i : ℕ) (side : Bool)
  | tail (m : ℕ) (a : Fin 3)
  deriving DecidableEq

private def caseABucketValue (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) : CaseABBucket → ℤ
  | .small01 idx =>
    let v : ℤ := match idx with
      | 0 => 2 * (θ : ℤ)
      | 1 => -2 * (θ : ℤ)
      | 2 => -(2 * (θ : ℤ) - 1)
      | 3 => 2 * (θ : ℤ) - 1
    if caseABFlip01 θ t θ then -v else v
  | .pairS i side => signedPairSmall (2 * θ) i side (pairFlip (2 * θ) i)
  | .med0 idx =>
    let v : ℤ := match idx with
      | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 4
      | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 2)
    if caseABFlip01 θ t θ then -v else v
  | .med1 side =>
    let v : ℤ := if side then 4 * (θ : ℤ) + 3 * (t : ℤ) - 5 else -(4 * (θ : ℤ) + 3 * (t : ℤ) - 3)
    if caseABFlip01 θ t θ then -v else v
  | .pairM i side => signedPairMed (2 * θ) (6 * θ + 3 * t + 1) i side (pairFlip (2 * θ) i)
  | .big01 idx =>
    let v : ℤ := match idx with
      | 0 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 4)
      | 1 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
      | 2 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
      | 3 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 6)
    if caseABFlip01 θ t θ then -v else v
  | .pairB i side => signedPairBig (6 * θ + 3 * t + 1) i side (pairFlip (2 * θ) i)
  | .tail m a =>
    if hm : m < t then
      let d := triArcDiff (fun c ↦ f' (⟨m, hm⟩, c)) a
      if caseAFlipTail θ t f' then -d else d
    else 0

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

private theorem caseABucketValue_big01_inj {θ t : ℕ} (hθ : 4 ≤ θ) (ht : 2 ≤ t)
    (f' : Fin t × Fin 3 → ℤ) {idx₁ idx₂ : Fin 4}
    (heq : caseABucketValue θ t f' (.big01 idx₁) = caseABucketValue θ t f' (.big01 idx₂)) :
    idx₁ = idx₂ := by
  rcases fin4_cases idx₁ with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases idx₂ with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp only [caseABucketValue] at heq; split_ifs at heq <;> omega)

/-- Relation between `triArcDiff` and vertex difference `g b - g a` on a directed 3-cycle arc. -/
theorem triArcDiff_eq_diffLabel_fin3 {g : Fin 3 → ℤ} {a b : Fin 3}
    (hab : (Digraph.directedCycle 3).Adj a b) :
    triArcDiff g a = g b - g a := by
  rw [Digraph.directedCycle_adj] at hab
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [triArcDiff_def] at hab ⊢

private def swap02 (a : Fin 3) : Fin 3 :=
  match a with | 0 => 2 | 1 => 1 | 2 => 0

private lemma swap02_inj {a₁ a₂ : Fin 3} (h : swap02 a₁ = swap02 a₂) : a₁ = a₂ := by
  rcases fin3_cases a₁ with rfl | rfl | rfl <;>
    rcases fin3_cases a₂ with rfl | rfl | rfl <;>
    first | rfl | cases h

private def rawCaseAArcBucket (θ t : ℕ) (j : Fin (2 * θ + t)) (a : Fin 3) : CaseABBucket :=
  if j.1 = 0 then
    match a with | 0 => .small01 0 | 1 => .med0 0 | 2 => .big01 0
  else if j.1 = 1 then
    match a with | 0 => .big01 1 | 1 => .small01 1 | 2 => .med0 1
  else if j.1 = 2 then
    match a with | 0 => .big01 2 | 1 => .med1 false | 2 => .small01 2
  else if j.1 = 3 then
    match a with | 0 => .med1 true | 1 => .small01 3 | 2 => .big01 3
  else if j.1 < 2 * θ then
    let i := (j.1 + 1) / 2
    if j.1 % 2 = 1 then
      match a with | 0 => .pairB i false | 1 => .pairS i false | 2 => .pairM i false
    else
      match a with | 0 => .pairS i true | 1 => .pairM i true | 2 => .pairB i true
  else
    .tail (j.1 - 2 * θ) a

private def caseAArcBucket (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ)
    (j : Fin (2 * θ + t)) (a : Fin 3) : CaseABBucket :=
  rawCaseAArcBucket θ t j (if caseAFlip θ t f' j then swap02 a else a)

private theorem caseAArcBucket_valid {θ t : ℕ} (_hθ : 4 ≤ θ) (_ht : 2 ≤ t)
    (f' : Fin t × Fin 3 → ℤ) (j : Fin (2 * θ + t)) (a : Fin 3) :
    match caseAArcBucket θ t f' j a with
    | .pairS i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
    | .pairM i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
    | .pairB i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
    | .tail m _ => m < t
    | _ => True := by
  rcases j with ⟨j, hj⟩
  dsimp [caseAArcBucket, rawCaseAArcBucket]
  split_ifs <;> rcases fin3_cases a with rfl | rfl | rfl <;> dsimp only [swap02] <;>
    first
    | exact ⟨by omega, by omega,
        by first | (intro h; exact Bool.noConfusion h) | (intro _; omega),
        by first | (intro h; exact Bool.noConfusion h) | (intro _; omega)⟩
    | omega

/-- Triangle index inverse for `CaseABBucket`, used for fast bucket injectivity. -/
def caseABucketTriangle (θ : ℕ) : CaseABBucket → ℕ
  | .small01 idx => idx.1
  | .med0 idx => idx.1
  | .med1 side => if side then 3 else 2
  | .big01 idx => idx.1
  | .pairS i side => if side then 2 * i else 2 * i - 1
  | .pairM i side => if side then 2 * i else 2 * i - 1
  | .pairB i side => if side then 2 * i else 2 * i - 1
  | .tail m _ => 2 * θ + m

/-- Definitional unfolding of `caseABucketTriangle`. -/
lemma caseABucketTriangle_def (θ : ℕ) (b : CaseABBucket) :
    caseABucketTriangle θ b = match b with
      | .small01 idx => idx.1
      | .med0 idx => idx.1
      | .med1 side => if side then 3 else 2
      | .big01 idx => idx.1
      | .pairS i side => if side then 2 * i else 2 * i - 1
      | .pairM i side => if side then 2 * i else 2 * i - 1
      | .pairB i side => if side then 2 * i else 2 * i - 1
      | .tail m _ => 2 * θ + m := rfl

private theorem caseABucketTriangle_rawCaseAArcBucket {θ t : ℕ}
    (j : Fin (2 * θ + t)) (a : Fin 3) :
    caseABucketTriangle θ (rawCaseAArcBucket θ t j a) = j.1 := by
  dsimp [rawCaseAArcBucket]
  split_ifs <;> rcases fin3_cases a with rfl | rfl | rfl <;> dsimp [caseABucketTriangle] <;> omega

private theorem rawCaseAArcBucket_inj {θ t : ℕ}
    {j₁ j₂ : Fin (2 * θ + t)} {a₁ a₂ : Fin 3}
    (heq : rawCaseAArcBucket θ t j₁ a₁ = rawCaseAArcBucket θ t j₂ a₂) :
    j₁ = j₂ ∧ a₁ = a₂ := by
  have hj : j₁ = j₂ := by
    ext
    calc j₁.1 = caseABucketTriangle θ (rawCaseAArcBucket θ t j₁ a₁) :=
          (caseABucketTriangle_rawCaseAArcBucket j₁ a₁).symm
      _ = caseABucketTriangle θ (rawCaseAArcBucket θ t j₂ a₂) :=
          congrArg (caseABucketTriangle θ) heq
      _ = j₂.1 := caseABucketTriangle_rawCaseAArcBucket j₂ a₂
  subst hj
  refine ⟨rfl, ?_⟩
  dsimp [rawCaseAArcBucket] at heq
  split_ifs at heq <;> rcases fin3_cases a₁ with rfl | rfl | rfl <;>
    rcases fin3_cases a₂ with rfl | rfl | rfl <;>
    simp only [CaseABBucket.tail.injEq, true_and, Fin.ext_iff, reduceCtorEq] at heq <;>
    first | rfl | omega

private theorem caseAArcBucket_inj {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    {j₁ j₂ : Fin (2 * θ + t)} {a₁ a₂ : Fin 3}
    (heq : caseAArcBucket θ t f' j₁ a₁ = caseAArcBucket θ t f' j₂ a₂) :
    j₁ = j₂ ∧ a₁ = a₂ := by
  obtain ⟨rfl, ha⟩ := rawCaseAArcBucket_inj heq
  refine ⟨rfl, ?_⟩
  by_cases hfl : caseAFlip θ t f' j₁ = true
  · simp only [hfl, ↓reduceIte] at ha; exact swap02_inj ha
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at ha; exact ha

private def unflippedCaseABucketValue (θ t : ℕ) (f' : Fin t × Fin 3 → ℤ) : CaseABBucket → ℤ
  | .small01 idx => match idx with
    | 0 => 2 * (θ : ℤ) | 1 => -2 * (θ : ℤ) | 2 => -(2 * (θ : ℤ) - 1) | 3 => 2 * (θ : ℤ) - 1
  | .pairS i side => pairSmall (2 * θ) i side
  | .med0 idx => match idx with
    | 0 => 4 * (θ : ℤ) + 3 * (t : ℤ) - 4 | 1 => -(4 * (θ : ℤ) + 3 * (t : ℤ) - 2)
  | .med1 side => if side then 4 * (θ : ℤ) + 3 * (t : ℤ) - 5 else -(4 * (θ : ℤ) + 3 * (t : ℤ) - 3)
  | .pairM i side => pairMed (2 * θ) (6 * θ + 3 * t + 1) i side
  | .big01 idx => match idx with
    | 0 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 4)
    | 1 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
    | 2 => 6 * (θ : ℤ) + 3 * (t : ℤ) - 4
    | 3 => -(6 * (θ : ℤ) + 3 * (t : ℤ) - 6)
  | .pairB i side => pairBig (6 * θ + 3 * t + 1) i side
  | .tail m a => if hm : m < t then triArcDiff (fun c ↦ f' (⟨m, hm⟩, c)) a else 0

private theorem caseABucketValue_raw_eq {θ t : ℕ} (f' : Fin t × Fin 3 → ℤ)
    (j : Fin (2 * θ + t)) (a : Fin 3) :
    caseABucketValue θ t f' (rawCaseAArcBucket θ t j a) =
      if caseAFlip θ t f' j then
        -unflippedCaseABucketValue θ t f' (rawCaseAArcBucket θ t j a)
      else
        unflippedCaseABucketValue θ t f' (rawCaseAArcBucket θ t j a) := by
  dsimp only [rawCaseAArcBucket, caseAFlip]
  split_ifs with h0 h1 h2 h3 hj2θ hodd <;>
    rcases fin3_cases a with rfl | rfl | rfl <;>
    simp only [caseABucketValue, unflippedCaseABucketValue, signedPairSmall_def, signedPairMed_def,
      signedPairBig_def] <;>
    split_ifs <;> first | rfl | omega

private theorem triArcDiff_caseA_eq_raw {θ t : ℕ} (hθ : 4 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    (j : Fin (2 * θ + t)) (a : Fin 3) :
    triArcDiff (fun c ↦ caseABaseLabel θ t f' (j, c)) a =
      unflippedCaseABucketValue θ t f' (rawCaseAArcBucket θ t j a) := by
  rcases j with ⟨j, hj⟩
  by_cases h0 : j = 0
  · subst h0
    rcases fin3_cases a with rfl | rfl | rfl <;>
      simp [triArcDiff_caseA_zero hθ, rawCaseAArcBucket, unflippedCaseABucketValue]
  · by_cases h1 : j = 1
    · subst h1
      rcases fin3_cases a with rfl | rfl | rfl <;>
        simp [triArcDiff_caseA_one hθ, rawCaseAArcBucket, unflippedCaseABucketValue]
    · by_cases h2 : j = 2
      · subst h2
        rcases fin3_cases a with rfl | rfl | rfl <;>
          simp [triArcDiff_caseA_two hθ, rawCaseAArcBucket, unflippedCaseABucketValue]
      · by_cases h3 : j = 3
        · subst h3
          rcases fin3_cases a with rfl | rfl | rfl <;>
            simp [triArcDiff_caseA_three hθ, rawCaseAArcBucket, unflippedCaseABucketValue]
        · by_cases hj2θ : j < 2 * θ
          · by_cases hodd : j % 2 = 1
            · let i := (j + 1) / 2
              have hi_eq : j = 2 * i - 1 := by omega
              have hj_eq : (⟨j, hj⟩ : Fin (2 * θ + t)) = ⟨2 * i - 1, by omega⟩ := by
                ext; exact hi_eq
              have htri := triArcDiff_caseA_pair_first f' (by omega : 3 ≤ i) (by omega : i ≤ θ)
              rw [hj_eq]
              have hraw : ∀ c : Fin 3, rawCaseAArcBucket θ t ⟨2 * i - 1, by omega⟩ c =
                  match c with
                  | 0 => .pairB i false | 1 => .pairS i false | 2 => .pairM i false := by
                intro c; dsimp only [rawCaseAArcBucket]
                have h0' : 2 * i - 1 ≠ 0 := by dsimp only [i]; omega
                have h1' : 2 * i - 1 ≠ 1 := by dsimp only [i]; omega
                have h2' : 2 * i - 1 ≠ 2 := by dsimp only [i]; omega
                have h3' : 2 * i - 1 ≠ 3 := by dsimp only [i]; omega
                have hlt' : 2 * i - 1 < 2 * θ := by dsimp only [i]; omega
                have hodd' : (2 * i - 1) % 2 = 1 := by dsimp only [i]; omega
                have hdiv' : (2 * i - 1 + 1) / 2 = i := by dsimp only [i]; omega
                simp only [h0', h1', h2', h3', hlt', hodd', hdiv', ↓reduceIte]
              rcases fin3_cases a with rfl | rfl | rfl <;>
                simp [htri, hraw, unflippedCaseABucketValue]
            · let i := (j + 1) / 2
              have hi_eq : j = 2 * i := by omega
              have hj_eq : (⟨j, hj⟩ : Fin (2 * θ + t)) = ⟨2 * i, by omega⟩ := by
                ext; exact hi_eq
              have htri := triArcDiff_caseA_pair_second f' (by omega : 2 ≤ i) (by omega : i < θ)
              rw [hj_eq]
              have hraw : ∀ c : Fin 3, rawCaseAArcBucket θ t ⟨2 * i, by omega⟩ c =
                  match c with | 0 => .pairS i true | 1 => .pairM i true | 2 => .pairB i true := by
                intro c; dsimp only [rawCaseAArcBucket]
                have h0' : 2 * i ≠ 0 := by dsimp only [i]; omega
                have h1' : 2 * i ≠ 1 := by dsimp only [i]; omega
                have h2' : 2 * i ≠ 2 := by dsimp only [i]; omega
                have h3' : 2 * i ≠ 3 := by dsimp only [i]; omega
                have hlt' : 2 * i < 2 * θ := by dsimp only [i]; omega
                have hodd' : ¬ ((2 * i) % 2 = 1) := by dsimp only [i]; omega
                have hdiv' : (2 * i + 1) / 2 = i := by dsimp only [i]; omega
                simp only [h0', h1', h2', h3', hlt', hodd', hdiv', ↓reduceIte]
              rcases fin3_cases a with rfl | rfl | rfl <;>
                simp [htri, hraw, unflippedCaseABucketValue]
          · let m : Fin t := ⟨j - 2 * θ, by omega⟩
            have hm_eq : (⟨j, hj⟩ : Fin (2 * θ + t)) = ⟨2 * θ + m.1, by omega⟩ := by
              ext; dsimp [m]; omega
            rw [hm_eq]
            have hraw : rawCaseAArcBucket θ t ⟨2 * θ + m.1, by omega⟩ a = .tail m.1 a := by
              dsimp only [rawCaseAArcBucket]
              have h0' : 2 * θ + m.1 ≠ 0 := by omega
              have h1' : 2 * θ + m.1 ≠ 1 := by omega
              have h2' : 2 * θ + m.1 ≠ 2 := by omega
              have h3' : 2 * θ + m.1 ≠ 3 := by omega
              have hlt' : ¬ (2 * θ + m.1 < 2 * θ) := by omega
              have hsub' : 2 * θ + m.1 - 2 * θ = m.1 := by omega
              simp only [h0', h1', h2', h3', hlt', hsub', ↓reduceIte]
            rw [hraw, triArcDiff_caseA_tail]
            dsimp [unflippedCaseABucketValue]
            rw [ite_eq_left m.2]

private theorem diffLabel_caseA_eq_bucket {θ t : ℕ} (hθ : 4 ≤ θ) (f' : Fin t × Fin 3 → ℤ)
    {j : Fin (2 * θ + t)} {a b : Fin 3} (hab : (Digraph.directedCycle 3).Adj a b) :
    diffLabel (applyTriangleFlips (caseAFlip θ t f') (caseABaseLabel θ t f')) (j, a) (j, b) =
      caseABucketValue θ t f' (caseAArcBucket θ t f' j a) := by
  have hadj : (Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3)).Adj
      (j, a) (j, b) := by
    rw [Digraph.disjointCopies_adj]; exact ⟨rfl, hab⟩
  rw [applyTriangleFlips_diffLabel _ _ hadj]
  dsimp [caseAArcBucket]
  by_cases hfl : caseAFlip θ t f' j = true
  · simp [hfl, caseABucketValue_raw_eq, triArcDiff_caseA_eq_raw hθ]; rfl
  · simp [hfl, caseABucketValue_raw_eq, triArcDiff_caseA_eq_raw hθ]

private def nextFin3 (a : Fin 3) : Fin 3 :=
  match a with | 0 => 1 | 1 => 2 | 2 => 0

private lemma directedCycle3_adj_nextFin3 (a : Fin 3) :
    (Digraph.directedCycle 3).Adj a (nextFin3 a) := by
  fin_cases a <;> rw [Digraph.directedCycle_adj] <;> decide

private theorem caseABucketValue_abs_bounds {θ t : ℕ}
    (hθ_lo : 3 * t - 2 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ (3 * t - 2 : ℤ))
    {b : CaseABBucket}
    (hv : match b with
      | .pairS i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairM i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairB i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .tail m _ => m < t
      | _ => True) :
    match b with
    | .small01 _ => 2 * (θ : ℤ) - 1 ≤ |caseABucketValue θ t f' b| ∧
        |caseABucketValue θ t f' b| ≤ 2 * (θ : ℤ)
    | .pairS i _ => (θ : ℤ) ≤ |caseABucketValue θ t f' b| ∧
        |caseABucketValue θ t f' b| ≤ 2 * (θ : ℤ) - 2 ∧
        (|caseABucketValue θ t f' b| = 3 * (t : ℤ) - 2 → i = θ)
    | .med0 _ => 4 * (θ : ℤ) + 3 * (t : ℤ) - 4 ≤ |caseABucketValue θ t f' b| ∧
        |caseABucketValue θ t f' b| ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 2
    | .med1 _ => |caseABucketValue θ t f' b| = 4 * (θ : ℤ) + 3 * (t : ℤ) - 5 ∨
        |caseABucketValue θ t f' b| = 4 * (θ : ℤ) + 3 * (t : ℤ) - 3
    | .pairM _ _ => (θ : ℤ) + 3 * (t : ℤ) + 1 ≤ |caseABucketValue θ t f' b| ∧
        |caseABucketValue θ t f' b| ≤ 4 * (θ : ℤ) + 3 * (t : ℤ) - 7
    | .big01 _ => 6 * (θ : ℤ) + 3 * (t : ℤ) - 6 ≤ |caseABucketValue θ t f' b| ∧
        |caseABucketValue θ t f' b| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 2
    | .pairB _ _ => 2 * (θ : ℤ) + 3 * (t : ℤ) + 1 ≤ |caseABucketValue θ t f' b| ∧
        |caseABucketValue θ t f' b| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 7
    | .tail _ _ => |caseABucketValue θ t f' b| ≤ 3 * (t : ℤ) - 2 := by
  have hθ : 4 ≤ θ := by omega
  have hθ' : (4 : ℤ) ≤ (θ : ℤ) := by omega
  have ht' : (2 : ℤ) ≤ (t : ℤ) := by omega
  have hθ_lo' : 3 * (t : ℤ) - 2 ≤ (θ : ℤ) := by omega
  have hθ_hi' : (θ : ℤ) ≤ 3 * (t : ℤ) := by omega
  cases b with
  | small01 idx =>
    rcases fin4_cases idx with rfl | rfl | rfl | rfl <;>
      dsimp only [caseABucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | pairS i side =>
    rcases hv with ⟨hi2, hiθ, _, _⟩
    have hi2' : (2 : ℤ) ≤ (i : ℤ) := by omega
    have hiθ' : (i : ℤ) ≤ (θ : ℤ) := by omega
    cases side <;> simp only [caseABucketValue, signedPairSmall_def, pairSmall_def] <;>
      split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> first
        | (rw [le_abs]; omega)
        | (rw [abs_le]; omega)
        | (intro h; rw [abs_of_pos (by omega)] at h; omega)
        | (intro h; rw [abs_of_neg (by omega)] at h; omega)
  | med0 idx =>
    rcases fin2_cases idx with rfl | rfl <;>
      dsimp only [caseABucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | med1 side =>
    cases side <;> dsimp [caseABucketValue] <;> split_ifs <;> try simp only [abs_neg]
    · right; rw [abs_of_pos (by omega)]
    · right; rw [abs_of_pos (by omega)]
    · left; rw [abs_of_pos (by omega)]
    · left; rw [abs_of_pos (by omega)]
  | pairM i side =>
    rcases hv with ⟨hi2, hiθ, hside_t, hside_f⟩
    have hi2' : (2 : ℤ) ≤ (i : ℤ) := by omega
    have hiθ' : (i : ℤ) ≤ (θ : ℤ) := by omega
    cases side
    · have hi3 : 3 ≤ i := hside_f rfl
      have hi3' : (3 : ℤ) ≤ (i : ℤ) := by omega
      simp only [caseABucketValue, signedPairMed_def, pairMed_def]
      push_cast
      split_ifs <;> first
        | (rw [abs_of_pos (by omega)]; omega)
        | (rw [abs_of_neg (by omega)]; omega)
    · have hiθ_lt : i < θ := hside_t rfl
      have hiθ_lt' : (i : ℤ) < (θ : ℤ) := by omega
      simp only [caseABucketValue, signedPairMed_def, pairMed_def]
      push_cast
      split_ifs <;> first
        | (rw [abs_of_pos (by omega)]; omega)
        | (rw [abs_of_neg (by omega)]; omega)
  | big01 idx =>
    rcases fin4_cases idx with rfl | rfl | rfl | rfl <;>
      dsimp only [caseABucketValue] <;> split_ifs <;> rw [le_abs, abs_le] <;> omega
  | pairB i side =>
    rcases hv with ⟨hi2, hiθ, hside_t, hside_f⟩
    have hi2' : (2 : ℤ) ≤ (i : ℤ) := by omega
    have hiθ' : (i : ℤ) ≤ (θ : ℤ) := by omega
    cases side
    · have hi3 : 3 ≤ i := hside_f rfl
      have hi3' : (3 : ℤ) ≤ (i : ℤ) := by omega
      simp only [caseABucketValue, signedPairBig_def, pairBig_def]
      push_cast
      split_ifs <;> first
        | (rw [abs_of_pos (by omega)]; omega)
        | (rw [abs_of_neg (by omega)]; omega)
    · have hiθ_lt : i < θ := hside_t rfl
      have hiθ_lt' : (i : ℤ) < (θ : ℤ) := by omega
      simp only [caseABucketValue, signedPairBig_def, pairBig_def]
      push_cast
      split_ifs <;> first
        | (rw [abs_of_pos (by omega)]; omega)
        | (rw [abs_of_neg (by omega)]; omega)
  | tail m a =>
    dsimp [caseABucketValue]
    rw [dite_eq_left hv]
    have hadj : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj
        (⟨m, hv⟩, a) (⟨m, hv⟩, nextFin3 a) := by
      rw [Digraph.disjointCopies_adj]; exact ⟨rfl, directedCycle3_adj_nextFin3 a⟩
    have hm_le := hf'_max _ _ hadj
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_apply,
      ← triArcDiff_eq_diffLabel_fin3 (g := fun c ↦ f' (⟨m, hv⟩, c))
        (directedCycle3_adj_nextFin3 a)] at hm_le
    split_ifs <;> simpa using hm_le

private def caseABucketRank : CaseABBucket → ℕ
  | .tail _ _ => 0
  | .pairS _ _ => 1
  | .small01 _ => 2
  | .pairM _ _ => 3
  | .med1 _ => 4
  | .med0 _ => 5
  | .pairB _ _ => 6
  | .big01 _ => 7

private theorem caseABucketValue_inj_tail {θ t : ℕ}
    (hθ_lo : 3 * t - 2 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ (3 * t - 2 : ℤ))
    (hf'_uniq : ∀ p₁ q₁ p₂ q₂,
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₁ q₁ →
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₂ q₂ →
      arcMagnitude f' p₁ q₁ = (3 * t - 2 : ℤ) →
      arcMagnitude f' p₂ q₂ = (3 * t - 2 : ℤ) →
      p₁ = p₂ ∧ q₁ = q₂)
    {m₁ : ℕ} {a₁ : Fin 3} (hv₁ : m₁ < t) {b₂ : CaseABBucket}
    (hv₂ : match b₂ with
      | .pairS i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairM i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairB i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .tail m _ => m < t
      | _ => True)
    (heq : caseABucketValue θ t f' (.tail m₁ a₁) = caseABucketValue θ t f' b₂) :
    CaseABBucket.tail m₁ a₁ = b₂ := by
  have hθ : 4 ≤ θ := by omega
  have habs : |caseABucketValue θ t f' (.tail m₁ a₁)| = |caseABucketValue θ t f' b₂| :=
    congrArg abs heq
  have hb₁ := caseABucketValue_abs_bounds hθ_lo hθ_hi ht hf'_max (b := .tail m₁ a₁) hv₁
  have hb₂ := caseABucketValue_abs_bounds hθ_lo hθ_hi ht hf'_max hv₂
  cases b₂ with
  | tail m₂ a₂ =>
    dsimp [caseABucketValue] at heq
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
      by_cases hfl : caseAFlipTail θ t f' = true <;>
        simp only [hfl, ↓reduceIte, Bool.false_eq_true] at heq <;> omega
    have hpq := hf'_gdl.2 hadj₁ hadj₂ hdiff_eq
    have hm_eq : m₁ = m₂ := congrArg (fun x : Fin t × Fin 3 ↦ x.1.1) hpq.1
    have ha_eq : a₁ = a₂ := congrArg (fun x : Fin t × Fin 3 ↦ x.2) hpq.1
    subst hm_eq; subst ha_eq; rfl
  | pairS i side =>
    have hi_eq : i = θ := hb₂.2.2 (by omega)
    subst i
    have hside : side = false := by
      by_contra hs
      exact absurd (hv₂.2.2.1 (Bool.eq_true_of_not_eq_false hs)) (lt_irrefl _)
    subst hside
    dsimp [caseABucketValue] at heq
    rw [dite_eq_left hv₁] at heq
    by_cases htail : caseAFlipTail θ t f' = true
    · obtain ⟨hθ_eq, m₀, a₀, hm₀⟩ := caseAFlipTail_iff.mp htail
      simp only [htail, ↓reduceIte] at heq
      let p₁ : Fin t × Fin 3 := (⟨m₁, hv₁⟩, a₁)
      let q₁ : Fin t × Fin 3 := (⟨m₁, hv₁⟩, nextFin3 a₁)
      let p₂ : Fin t × Fin 3 := (m₀, a₀)
      let q₂ : Fin t × Fin 3 := (m₀, nextFin3 a₀)
      have hadj₁ : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₁ q₁ := by
        rw [Digraph.disjointCopies_adj]; exact ⟨rfl, directedCycle3_adj_nextFin3 a₁⟩
      have hadj₂ : (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₂ q₂ := by
        rw [Digraph.disjointCopies_adj]; exact ⟨rfl, directedCycle3_adj_nextFin3 a₀⟩
      have hsp_mag : |signedPairSmall (2 * θ) θ false (pairFlip (2 * θ) θ)| =
          3 * (t : ℤ) - 2 := by
        simp only [signedPairSmall_def, pairSmall_def]
        split_ifs <;> first | (rw [abs_of_pos (by omega)]; omega) |
          (rw [abs_of_neg (by omega)]; omega)
      have hm₁_mag : arcMagnitude f' p₁ q₁ = (3 * t - 2 : ℤ) := by
        rw [arcMagnitude_apply, ← diffLabel_apply]
        dsimp only [p₁, q₁]
        rw [diffLabel_apply,
          ← triArcDiff_eq_diffLabel_fin3 (g := fun c ↦ f' (⟨m₁, hv₁⟩, c))
            (directedCycle3_adj_nextFin3 a₁)]
        have hneg : |triArcDiff (fun c ↦ f' (⟨m₁, hv₁⟩, c)) a₁| =
            |-triArcDiff (fun c ↦ f' (⟨m₁, hv₁⟩, c)) a₁| := (abs_neg _).symm
        rw [hneg, heq]; exact hsp_mag
      have hm₂_mag : arcMagnitude f' p₂ q₂ = (3 * t - 2 : ℤ) := by
        rw [arcMagnitude_apply, ← diffLabel_apply]
        dsimp only [p₂, q₂]
        rw [diffLabel_apply,
          ← triArcDiff_eq_diffLabel_fin3 (g := fun c ↦ f' (m₀, c))
            (directedCycle3_adj_nextFin3 a₀), hm₀]
        exact hsp_mag
      have hpq := hf'_uniq p₁ q₁ p₂ q₂ hadj₁ hadj₂ hm₁_mag hm₂_mag
      have hfin : (⟨m₁, hv₁⟩ : Fin t) = m₀ := congrArg Prod.fst hpq.1
      have ha_eq : a₁ = a₀ := congrArg Prod.snd hpq.1
      subst ha_eq
      rw [hfin, hm₀] at heq
      rw [abs_eq (by omega)] at hsp_mag
      rcases hsp_mag with h | h <;> omega
    · have htail' : caseAFlipTail θ t f' = false := Bool.eq_false_iff.mpr htail
      simp only [htail', Bool.false_eq_true, ↓reduceIte] at heq
      have hθ_eq : θ = 3 * t - 2 := by
        have habs_sp : |signedPairSmall (2 * θ) θ false (pairFlip (2 * θ) θ)| = (θ : ℤ) := by
          simp only [signedPairSmall_def, pairSmall_def]
          split_ifs <;> first | (rw [abs_of_pos (by omega)]; omega) |
            (rw [abs_of_neg (by omega)]; omega)
        have hle : |triArcDiff (fun c ↦ f' (⟨m₁, hv₁⟩, c)) a₁| ≤ 3 * (t : ℤ) - 2 := by
          dsimp [caseABucketValue] at hb₁
          rw [dite_eq_left hv₁] at hb₁
          simp only [htail', Bool.false_eq_true, ↓reduceIte] at hb₁
          exact hb₁
        rw [heq, habs_sp] at hle
        omega
      exact absurd (caseAFlipTail_iff.mpr ⟨hθ_eq, ⟨m₁, hv₁⟩, a₁, heq⟩) htail
  | _ => dsimp only at hb₁ hb₂; omega

private theorem caseABucketValue_inj_non_tail {θ t : ℕ}
    (hθ_lo : 3 * t - 2 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ (3 * t - 2 : ℤ))
    {b₁ b₂ : CaseABBucket}
    (hv₁ : match b₁ with
      | .pairS i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairM i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairB i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .tail m _ => m < t
      | _ => True)
    (hv₂ : match b₂ with
      | .pairS i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairM i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairB i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .tail m _ => m < t
      | _ => True)
    (hnot1 : ∀ m a, b₁ ≠ .tail m a) (hnot2 : ∀ m a, b₂ ≠ .tail m a)
    (hrank : caseABucketRank b₁ ≤ caseABucketRank b₂)
    (heq : caseABucketValue θ t f' b₁ = caseABucketValue θ t f' b₂) :
    b₁ = b₂ := by
  have hθ : 4 ≤ θ := by omega
  have habs : |caseABucketValue θ t f' b₁| = |caseABucketValue θ t f' b₂| := congrArg abs heq
  have hb₁ := caseABucketValue_abs_bounds hθ_lo hθ_hi ht hf'_max hv₁
  have hb₂ := caseABucketValue_abs_bounds hθ_lo hθ_hi ht hf'_max hv₂
  cases b₁ with
  | tail m₁ a₁ => exact absurd rfl (hnot1 m₁ a₁)
  | pairS i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairS i₂ s₂ =>
      simp only [caseABucketValue, signedPairSmall_def, pairSmall_def] at heq
      have hi_eq : i₁ = i₂ := by cases s₁ <;> cases s₂ <;> split_ifs at heq <;> omega
      subst hi_eq
      have hs_eq : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;> split_ifs at heq <;> first | rfl | contradiction | omega
      subst hs_eq; rfl
    | _ => dsimp [caseABucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | small01 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | small01 idx₂ =>
      rcases fin4_cases idx₁ with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases idx₂ with rfl | rfl | rfl | rfl <;>
        first | rfl | (dsimp only [caseABucketValue] at heq; split_ifs at heq <;> omega)
    | _ => dsimp [caseABucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | pairM i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairM i₂ s₂ =>
      simp only [caseABucketValue, signedPairMed_def, pairMed_def] at heq
      have his_eq : i₁ = i₂ ∧ s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;> split_ifs at heq <;>
          first | exact ⟨by omega, rfl⟩ | contradiction | omega
      rcases his_eq with ⟨rfl, rfl⟩; rfl
    | pairB i₂ y₂ =>
      dsimp [caseABucketValue] at heq
      exact absurd heq.symm (exists_pairFlip_no_conflict hθ (by omega) (by omega)
        hv₂.1 hv₂.2.1 hv₁.1 hv₁.2.1 y₂ s₁)
    | _ => dsimp [caseABucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | med1 s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | med1 s₂ =>
      cases s₁ <;> cases s₂ <;>
        first | rfl | (dsimp [caseABucketValue] at heq; split_ifs at heq <;> omega)
    | med0 idx₂ =>
      rcases fin2_cases idx₂ with rfl | rfl <;> cases s₁ <;>
        dsimp [caseABucketValue] at heq <;> split_ifs at heq <;> omega
    | pairB i₂ x₂ =>
      dsimp [caseABucketValue] at heq
      exact absurd heq.symm (caseAB_no_pi1_med_collision hθ_lo (by omega) ht
        hv₂.1 hv₂.2.1 le_rfl x₂ s₁)
    | _ => dsimp [caseABucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | med0 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | med0 idx₂ =>
      rcases fin2_cases idx₁ with rfl | rfl <;> rcases fin2_cases idx₂ with rfl | rfl <;>
        first | rfl | (dsimp [caseABucketValue] at heq; split_ifs at heq <;> omega)
    | pairB i₂ x₂ =>
      dsimp [caseABucketValue] at heq
      rcases fin2_cases idx₁ with rfl | rfl <;> cases x₂
      · exact absurd heq.symm (caseAB_no_pi0_med_collision (N := θ) (t := t) false true)
      · exact absurd heq.symm (caseAB_no_pi0_med_collision (N := θ) (t := t) true true)
      · exact absurd heq.symm (caseAB_no_pi0_med_collision (N := θ) (t := t) false false)
      · exact absurd heq.symm (caseAB_no_pi0_med_collision (N := θ) (t := t) true false)
    | _ => dsimp [caseABucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | pairB i₁ s₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | pairB i₂ s₂ =>
      simp only [caseABucketValue, signedPairBig_def, pairBig_def] at heq
      have his_eq : i₁ = i₂ ∧ s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;> split_ifs at heq <;>
          first | exact ⟨by omega, rfl⟩ | contradiction | omega
      rcases his_eq with ⟨rfl, rfl⟩; rfl
    | _ => dsimp [caseABucketRank] at hrank; dsimp only at hb₁ hb₂; omega
  | big01 idx₁ =>
    cases b₂ with
    | tail m₂ a₂ => exact absurd rfl (hnot2 m₂ a₂)
    | big01 idx₂ => exact congrArg CaseABBucket.big01 (caseABucketValue_big01_inj hθ ht f' heq)
    | _ => dsimp [caseABucketRank] at hrank; dsimp only at hb₁ hb₂; omega

private theorem caseABucketValue_inj {θ t : ℕ}
    (hθ_lo : 3 * t - 2 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ (3 * t - 2 : ℤ))
    (hf'_uniq : ∀ p₁ q₁ p₂ q₂,
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₁ q₁ →
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₂ q₂ →
      arcMagnitude f' p₁ q₁ = (3 * t - 2 : ℤ) →
      arcMagnitude f' p₂ q₂ = (3 * t - 2 : ℤ) →
      p₁ = p₂ ∧ q₁ = q₂)
    {b₁ b₂ : CaseABBucket}
    (hv₁ : match b₁ with
      | .pairS i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairM i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairB i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .tail m _ => m < t
      | _ => True)
    (hv₂ : match b₂ with
      | .pairS i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairM i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .pairB i side => 2 ≤ i ∧ i ≤ θ ∧ (side = true → i < θ) ∧ (side = false → 3 ≤ i)
      | .tail m _ => m < t
      | _ => True)
    (heq : caseABucketValue θ t f' b₁ = caseABucketValue θ t f' b₂) :
    b₁ = b₂ := by
  by_cases h1 : ∃ m a, b₁ = .tail m a
  · rcases h1 with ⟨m₁, a₁, rfl⟩
    exact caseABucketValue_inj_tail hθ_lo hθ_hi ht hf'_gdl hf'_max hf'_uniq hv₁ hv₂ heq
  · by_cases h2 : ∃ m a, b₂ = .tail m a
    · rcases h2 with ⟨m₂, a₂, rfl⟩
      exact (caseABucketValue_inj_tail hθ_lo hθ_hi ht hf'_gdl hf'_max hf'_uniq
        hv₂ hv₁ heq.symm).symm
    · have hnot1 : ∀ m a, b₁ ≠ .tail m a := fun m a h ↦ h1 ⟨m, a, h⟩
      have hnot2 : ∀ m a, b₂ ≠ .tail m a := fun m a h ↦ h2 ⟨m, a, h⟩
      by_cases hrank : caseABucketRank b₁ ≤ caseABucketRank b₂
      · exact caseABucketValue_inj_non_tail hθ_lo hθ_hi ht hf'_max hv₁ hv₂ hnot1 hnot2 hrank heq
      · exact (caseABucketValue_inj_non_tail hθ_lo hθ_hi ht hf'_max hv₂ hv₁ hnot2 hnot1
          (by omega) heq.symm).symm

private theorem caseABucketValue_big01_not_one {θ t : ℕ} (hθ : 4 ≤ θ)
    (f' : Fin t × Fin 3 → ℤ) {idx : Fin 4} (hidx : idx ≠ 1) :
    |caseABucketValue θ t f' (.big01 idx)| ≤ 6 * (θ : ℤ) + 3 * (t : ℤ) - 4 ∧
    |caseABucketValue θ t f' (.big01 idx)| ≠ 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by
  rcases idx with ⟨_ | _ | _ | _ | _, h⟩
  · dsimp [caseABucketValue]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
      first | (rw [abs_le]; omega) | (intro heq; rw [abs_eq (by omega)] at heq; omega)
  · exact absurd (Fin.ext rfl) hidx
  · dsimp [caseABucketValue]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
      first | (rw [abs_le]; omega) | (intro heq; rw [abs_eq (by omega)] at heq; omega)
  · dsimp [caseABucketValue]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
      first | (rw [abs_le]; omega) | (intro heq; rw [abs_eq (by omega)] at heq; omega)
  · omega

end CaseABuckets

section CaseAMain

/-- Inductive step for **Case A** (`n = 2θ + t`, `θ ∈ {3t - 2, 3t - 1, 3t}`, `t ≥ 2`) of Lemma 7
(`Gracefull2019.tex`, lines 388–535). -/
theorem caseA_exists_bounded_labeling {θ t : ℕ}
    (hθ_lo : 3 * t - 2 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    (hind : HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) (3 * (t : ℤ) - 2)) :
    HasBoundedGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3))
      (3 * ((2 * θ + t : ℕ) : ℤ) - 2) := by
  have hθ : 4 ≤ θ := by omega
  obtain ⟨f', hf'_gdl, hf'_max, hf'_uniq⟩ := hind
  let f := applyTriangleFlips (caseAFlip θ t f') (caseABaseLabel θ t f')
  have hbij : Set.BijOn f Set.univ
      (Set.Icc 1 (Fintype.card (Fin (2 * θ + t) × Fin 3) : ℤ)) :=
    applyTriangleFlips_bijOn _ (caseABaseLabel_bijOn hθ ht hf'_gdl.1)
  have hbound : (3 * ((2 * θ + t : ℕ) : ℤ) - 2) = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 := by
    push_cast; ring
  have hdiff_inj : ∀ {p₁ q₁ p₂ q₂ : Fin (2 * θ + t) × Fin 3},
      (Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3)).Adj p₁ q₁ →
      (Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3)).Adj p₂ q₂ →
      diffLabel f p₁ q₁ = diffLabel f p₂ q₂ →
      p₁ = p₂ ∧ q₁ = q₂ := by
    rintro ⟨j₁, a₁⟩ ⟨k₁, b₁⟩ ⟨j₂, a₂⟩ ⟨k₂, b₂⟩ hadj₁ hadj₂ hdiff
    rw [Digraph.disjointCopies_adj] at hadj₁ hadj₂
    rcases hadj₁ with ⟨rfl, hab₁⟩
    rcases hadj₂ with ⟨rfl, hab₂⟩
    rw [diffLabel_caseA_eq_bucket hθ f' hab₁, diffLabel_caseA_eq_bucket hθ f' hab₂] at hdiff
    have hbuck := caseABucketValue_inj hθ_lo hθ_hi ht hf'_gdl hf'_max hf'_uniq
      (caseAArcBucket_valid hθ ht f' j₁ a₁) (caseAArcBucket_valid hθ ht f' j₂ a₂) hdiff
    rcases caseAArcBucket_inj f' hbuck with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [Digraph.directedCycle_adj] at hab₁ hab₂
    exact Prod.ext rfl (Fin.ext (by omega))
  refine ⟨f, ⟨hbij, fun _ _ _ _ h₁ h₂ hd ↦ hdiff_inj h₁ h₂ hd⟩, ?_, ?_⟩
  · rintro ⟨j, a⟩ ⟨k, b⟩ hadj
    rw [Digraph.disjointCopies_adj] at hadj
    rcases hadj with ⟨rfl, hab⟩
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseA_eq_bucket hθ f' hab, hbound]
    have hv := caseAArcBucket_valid hθ ht f' j a
    have hb := caseABucketValue_abs_bounds hθ_lo hθ_hi ht hf'_max hv
    generalize hbkt : caseAArcBucket θ t f' j a = b at hv hb ⊢
    cases b <;> simp only at hv hb <;> omega
  · rintro ⟨j₁, a₁⟩ ⟨k₁, b₁⟩ ⟨j₂, a₂⟩ ⟨k₂, b₂⟩ hadj₁ hadj₂ hm₁ hm₂
    rw [Digraph.disjointCopies_adj] at hadj₁ hadj₂
    rcases hadj₁ with ⟨rfl, hab₁⟩
    rcases hadj₂ with ⟨rfl, hab₂⟩
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseA_eq_bucket hθ f' hab₁, hbound] at hm₁
    rw [arcMagnitude_apply, ← diffLabel_apply, diffLabel_caseA_eq_bucket hθ f' hab₂, hbound] at hm₂
    have h_is_big1 : ∀ (j : Fin (2 * θ + t)) (a : Fin 3),
        |caseABucketValue θ t f' (caseAArcBucket θ t f' j a)| = 6 * (θ : ℤ) + 3 * (t : ℤ) - 2 →
        caseAArcBucket θ t f' j a = .big01 1 := by
      intro j a hm
      have hv := caseAArcBucket_valid hθ ht f' j a
      have hb := caseABucketValue_abs_bounds hθ_lo hθ_hi ht hf'_max hv
      generalize hbk : caseAArcBucket θ t f' j a = b at hm hv hb
      cases b with
      | big01 idx =>
        by_contra hidx
        have hidx' : idx ≠ 1 := fun h ↦ hidx (congrArg CaseABBucket.big01 h)
        exact absurd hm (caseABucketValue_big01_not_one hθ f' hidx').2
      | _ => simp only at hv hb; omega
    rcases caseAArcBucket_inj f'
      ((h_is_big1 j₁ a₁ (by simpa using hm₁)).trans
        (h_is_big1 j₂ a₂ (by simpa using hm₂)).symm) with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [Digraph.directedCycle_adj] at hab₁ hab₂
    exact Prod.ext rfl (Fin.ext (by omega))

/-- Helper exposing `IsGracefulDifferenceLabeling` for the Case A labeling so Lemma 8 Case A can
reuse it directly. -/
theorem caseA_labeling_is_gdl {θ t : ℕ}
    (hθ_lo : 3 * t - 2 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_gdl : IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)) f')
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ (3 * t - 2 : ℤ))
    (hf'_uniq : ∀ p₁ q₁ p₂ q₂,
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₁ q₁ →
      (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p₂ q₂ →
      arcMagnitude f' p₁ q₁ = (3 * t - 2 : ℤ) →
      arcMagnitude f' p₂ q₂ = (3 * t - 2 : ℤ) →
      p₁ = p₂ ∧ q₁ = q₂) :
    IsGracefulDifferenceLabeling
      (Digraph.disjointCopies (Fin (2 * θ + t)) (Digraph.directedCycle 3))
      (applyTriangleFlips (caseAFlip θ t f') (caseABaseLabel θ t f')) := by
  have hθ : 4 ≤ θ := by omega
  refine ⟨applyTriangleFlips_bijOn _ (caseABaseLabel_bijOn hθ ht hf'_gdl.1), ?_⟩
  rintro ⟨j₁, a₁⟩ ⟨k₁, b₁⟩ ⟨j₂, a₂⟩ ⟨k₂, b₂⟩ hadj₁ hadj₂ hdiff
  rw [Digraph.disjointCopies_adj] at hadj₁ hadj₂
  rcases hadj₁ with ⟨rfl, hab₁⟩
  rcases hadj₂ with ⟨rfl, hab₂⟩
  rw [diffLabel_caseA_eq_bucket hθ f' hab₁, diffLabel_caseA_eq_bucket hθ f' hab₂] at hdiff
  have hbuck := caseABucketValue_inj hθ_lo hθ_hi ht hf'_gdl hf'_max hf'_uniq
    (caseAArcBucket_valid hθ ht f' j₁ a₁) (caseAArcBucket_valid hθ ht f' j₂ a₂) hdiff
  rcases caseAArcBucket_inj f' hbuck with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  rw [Digraph.directedCycle_adj] at hab₁ hab₂
  exact Prod.ext rfl (Fin.ext (by omega))

/-- Helper exposing the Case A arc magnitude bound away from `T_2` (`j.1 ≠ 1`) for Lemma 8. -/
theorem caseA_arc_not_c4_conflict {θ t : ℕ}
    (hθ_lo : 3 * t - 2 ≤ θ) (hθ_hi : θ ≤ 3 * t) (ht : 2 ≤ t)
    {f' : Fin t × Fin 3 → ℤ}
    (hf'_max : ∀ p q, (Digraph.disjointCopies (Fin t) (Digraph.directedCycle 3)).Adj p q →
      arcMagnitude f' p q ≤ (3 * t - 2 : ℤ))
    {j : Fin (2 * θ + t)} {a b : Fin 3} (hj1 : j.1 ≠ 1)
    (hab : (Digraph.directedCycle 3).Adj a b) :
    |diffLabel (applyTriangleFlips (caseAFlip θ t f') (caseABaseLabel θ t f')) (j, a) (j, b)| ≤
      6 * (θ : ℤ) + 3 * (t : ℤ) - 4 ∧
    |diffLabel (applyTriangleFlips (caseAFlip θ t f') (caseABaseLabel θ t f')) (j, a) (j, b)| ≠
      4 * (θ : ℤ) + 3 * (t : ℤ) := by
  have hθ : 4 ≤ θ := by omega
  rw [diffLabel_caseA_eq_bucket hθ f' hab]
  have hv := caseAArcBucket_valid hθ ht f' j a
  have hb := caseABucketValue_abs_bounds hθ_lo hθ_hi ht hf'_max hv
  generalize hbk : caseAArcBucket θ t f' j a = b at hv hb ⊢
  cases b with
  | big01 idx =>
    by_cases hidx : idx = 1
    · subst hidx
      exfalso
      let a₁ : Fin 3 := if caseAFlip θ t f' ⟨1, by omega⟩ then 2 else 0
      have h_t2 : caseAArcBucket θ t f' ⟨1, by omega⟩ a₁ = .big01 1 := by
        dsimp [caseAArcBucket, a₁]; split_ifs <;> rfl
      have h_eq := caseAArcBucket_inj f' (hbk.trans h_t2.symm)
      exact hj1 (congrArg Fin.val h_eq.1)
    · have h1 := (caseABucketValue_big01_not_one hθ f' hidx).1
      exact ⟨h1, by omega⟩
  | pairB i side =>
    dsimp only at hv
    simp only [caseABucketValue, signedPairBig_def, pairBig_def]
    split_ifs <;> refine ⟨?_, ?_⟩ <;> first
      | (rw [abs_le]; omega)
      | (intro h; rw [abs_eq (by omega)] at h; omega)
  | _ => simp only at hv hb; omega

end CaseAMain

end Papers.arxiv_1908_11300
