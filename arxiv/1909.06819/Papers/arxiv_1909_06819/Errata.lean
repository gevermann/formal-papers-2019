module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Bagheri, Alireza Moghadamfar,
   Farzaneh Ramezani, "Concerning Some Properties of Signed Graphs Associated With Specific
   Graphs", arXiv:1909.06819 (v1), https://arxiv.org/abs/1909.06819v1. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1909_06819.Auxiliary
public import Papers.arxiv_1909_06819.GP72Switching
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Automorphism

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Counterexamples and Sharp Repairs for `arXiv:1909.06819v1`

This module formalizes counterexamples and sharp repairs for two verified discrepancies in
Y. Bagheri, A. R. Moghaddamfar, and F. Ramezani, *Concerning Some Properties of Signed Graphs
Associated With Specific Graphs* (`arXiv:1909.06819v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Automorphism group presentation when `k ^ 2 ≡ -1 (mod n)` ((b),
   `main.tex:204`)**:
   The paper prints the relator `γ ^ 2 = 1` (`gpAutRelatorsPaperNegOne`) instead of
   `γ ^ 2 = β` (`gpAutRelatorsNegOneRepaired`). For every `n ≥ 1` with `k ^ 2 ≡ -1 (mod n)`,
   `γ ^ 2 = 1` forces `α ^ 2 = 1` (`presentedGroup_paper_negOne_alpha_sq_eq_one`). On the
   genuine non-sporadic instance `(n, k) = (13, 5)` (`gp13_5_satisfies_aut_b_hypotheses`),
   `|Aut(GP(13, 5))| = 52` (`card_aut_gp13_5`), whereas the literal presentation forces
   `α = 1` (`presentedGroup_paper_negOne_gp13_5_alpha_eq_one`) and collapses to `ℤ/2ℤ × ℤ/2ℤ`
   of cardinality `4` (`card_presentedGroup_paper_negOne_gp13_5_le_four`,
   `card_presentedGroup_paper_negOne_gp13_5_eq_four`), refuting the printed presentation
   (`aut_gp13_5_paper_presentation_false`). The repaired presentation with `γ ^ 2 = β` gives
   the true isomorphism (`aut_gp13_5_repaired_presentation`).
2. **Figure 3 drawing `(30)` on `GP(7, 2)` (`main.tex:1301-1326`)**:
   Under the full automorphism group `Aut(GP(7, 2))` (`gp72_aut_eq_dihedral`), the literal
   TikZ drawing `(30)` (`gp72Fig3Literal30`) is switching isomorphic to `0`-indexed
   `gp72Reps 14` (Figure 3 subfigure `(15)`) (`fig3_literal30_isSwitchingIso_rep14`) with orbit
   size `14` rather than `7` (`card_aut_orbit_fig3_literal30`), and is not switching isomorphic
   to the corrected `0`-indexed representative `gp72Reps 29`
   (`fig3_literal30_not_isSwitchingIso_rep29`), which realizes the omitted orbit of size `7`
   (`card_aut_orbit_gp72Reps_29`) distinct from all other `35` representatives
   (`gp72Reps_29_not_isSwitchingIso_of_ne`).

## Main declarations

* `Papers.arxiv_1909_06819.gp13_5_satisfies_aut_b_hypotheses`,
  `Papers.arxiv_1909_06819.card_aut_gp13_5`,
  `Papers.arxiv_1909_06819.presentedGroup_paper_negOne_alpha_sq_eq_one`,
  `Papers.arxiv_1909_06819.presentedGroup_paper_negOne_gp13_5_alpha_eq_one`,
  `Papers.arxiv_1909_06819.card_presentedGroup_paper_negOne_gp13_5_le_four`,
  `Papers.arxiv_1909_06819.card_presentedGroup_paper_negOne_gp13_5_eq_four`,
  `Papers.arxiv_1909_06819.aut_gp13_5_paper_presentation_false`,
  `Papers.arxiv_1909_06819.aut_gp13_5_repaired_presentation`.
* `Papers.arxiv_1909_06819.gp72_aut_eq_dihedral`,
  `Papers.arxiv_1909_06819.fig3_literal30_isSwitchingIso_rep14`,
  `Papers.arxiv_1909_06819.fig3_literal30_not_isSwitchingIso_rep29`,
  `Papers.arxiv_1909_06819.card_aut_orbit_fig3_literal30`,
  `Papers.arxiv_1909_06819.card_aut_orbit_gp72Reps_29`,
  `Papers.arxiv_1909_06819.gp72Reps_29_not_isSwitchingIso_of_ne`.

## Source correspondence

From `main.tex` (`arXiv:1909.06819v1`):
* Section 2, Theorem ((b), `main.tex:204`): `gp13_5_satisfies_aut_b_hypotheses`,
  `card_aut_gp13_5`, `presentedGroup_paper_negOne_alpha_sq_eq_one`,
  `presentedGroup_paper_negOne_gp13_5_alpha_eq_one`,
  `card_presentedGroup_paper_negOne_gp13_5_le_four`,
  `card_presentedGroup_paper_negOne_gp13_5_eq_four`,
  `aut_gp13_5_paper_presentation_false`, `aut_gp13_5_repaired_presentation`.
* Section 4, Figure 3 drawing `(30)` (`main.tex:1301-1326`): `gp72_aut_eq_dihedral`,
  `fig3_literal30_isSwitchingIso_rep14`, `fig3_literal30_not_isSwitchingIso_rep29`,
  `card_aut_orbit_fig3_literal30`, `card_aut_orbit_gp72Reps_29`,
  `gp72Reps_29_not_isSwitchingIso_of_ne`.

## Formalization Notes

See `README.md#formalization-notes` for full details on both source discrepancies.
-/

public section

namespace Papers.arxiv_1909_06819

open SimpleGraph

/-! ### 1. Automorphism Presentation Counterexample on `GP(13, 5)` and Repair -/

section AutPresentationErratum

/-- All standing and local hypotheses of the swap-type presentation with `k ^ 2 ≡ -1 (mod n)`
hold jointly on `(n, k) = (13, 5)`. -/
theorem gp13_5_satisfies_aut_b_hypotheses :
    (3 : ℕ) ≤ 13 ∧ (1 : ℕ) ≤ 5 ∧ 2 * 5 < 13 ∧ ¬ IsSporadicGPAutPair 13 5 ∧
      ((5 : ZMod 13) ^ 2 = -1) := by
  decide

/-- The full automorphism group of `GP(13, 5)` has cardinality `52`. -/
theorem card_aut_gp13_5 :
    Nat.card (generalizedPetersenGraph 13 5 ≃g generalizedPetersenGraph 13 5) = 52 := by
  obtain ⟨_, hk, hnk, hns, hneg1⟩ := gp13_5_satisfies_aut_b_hypotheses
  simpa using card_gpAut_of_sq_eq hk hnk hns (Or.inr hneg1)

/-- In the literal printed presentation for `k ^ 2 ≡ -1 (mod n)` (`γ ^ 2 = 1`), the rotation
generator `α` satisfies `α ^ 2 = 1` whenever `n ≥ 1` and `k ^ 2 ≡ -1 (mod n)`. -/
theorem presentedGroup_paper_negOne_alpha_sq_eq_one {n k : ℕ} (hn : 1 ≤ n)
    (hneg1 : (k : ZMod n) ^ 2 = -1) :
    (PresentedGroup.of (rels := gpAutRelatorsPaperNegOne n k) 0) ^ 2 = 1 := by
  let α : PresentedGroup (gpAutRelatorsPaperNegOne n k) := PresentedGroup.of 0
  let γ : PresentedGroup (gpAutRelatorsPaperNegOne n k) := PresentedGroup.of 2
  have hαn : α ^ n = 1 := by
    change PresentedGroup.mk _ (FreeGroup.of 0 ^ n) = 1
    exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsPaperNegOne_def, gpAutRelatorsOne_def])
  have hγ2 : γ ^ 2 = 1 := by
    change PresentedGroup.mk _ (FreeGroup.of 2 ^ 2) = 1
    exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsPaperNegOne_def, gpAutRelatorsOne_def])
  have hγγ : γ * γ = 1 := by rwa [← sq]
  have hαγ : α * γ = γ * α ^ k :=
    eq_of_mul_inv_eq_one
      (PresentedGroup.one_of_mem (by simp [gpAutRelatorsPaperNegOne_def, gpAutRelatorsOne_def]))
  have hpow : ∀ m : ℕ, α ^ m * γ = γ * α ^ (k * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc α ^ (m + 1) * γ = α ^ m * (α * γ) := by rw [pow_succ, mul_assoc]
        _ = α ^ m * (γ * α ^ k) := by rw [hαγ]
        _ = (α ^ m * γ) * α ^ k := (mul_assoc _ _ _).symm
        _ = (γ * α ^ (k * m)) * α ^ k := by rw [ih]
        _ = γ * (α ^ (k * m) * α ^ k) := mul_assoc _ _ _
        _ = γ * α ^ (k * (m + 1)) := by rw [← pow_add, mul_add, mul_one]
  have hkk : α = α ^ (k * k) := by
    calc α = α * (γ * γ) := by rw [hγγ, mul_one]
      _ = (α * γ) * γ := (mul_assoc _ _ _).symm
      _ = (γ * α ^ k) * γ := by rw [hαγ]
      _ = γ * (α ^ k * γ) := mul_assoc _ _ _
      _ = γ * (γ * α ^ (k * k)) := by rw [hpow k]
      _ = (γ * γ) * α ^ (k * k) := (mul_assoc _ _ _).symm
      _ = α ^ (k * k) := by rw [hγγ, one_mul]
  have : NeZero n := ⟨by omega⟩
  have hmod : ((k * k + 1 : ℕ) : ZMod n) = 0 := by
    push_cast
    rw [← sq, hneg1, neg_add_cancel]
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (k * k + 1) n).mp hmod
  change α ^ 2 = 1
  calc α ^ 2 = α * α := sq α
    _ = α ^ (k * k) * α := by rw [← hkk]
    _ = α ^ (k * k + 1) := (pow_succ α (k * k)).symm
    _ = α ^ (n * q) := by rw [hq]
    _ = (α ^ n) ^ q := pow_mul α n q
    _ = 1 := by rw [hαn, one_pow]

/-- In the literal presentation on `(13, 5)`, the rotation generator `α` collapses to `1`. -/
theorem presentedGroup_paper_negOne_gp13_5_alpha_eq_one :
    PresentedGroup.of (rels := gpAutRelatorsPaperNegOne 13 5) 0 = 1 := by
  let α : PresentedGroup (gpAutRelatorsPaperNegOne 13 5) := PresentedGroup.of 0
  have hα2 : α ^ 2 = 1 :=
    presentedGroup_paper_negOne_alpha_sq_eq_one (n := 13) (k := 5) (by decide)
      gp13_5_satisfies_aut_b_hypotheses.2.2.2.2
  have hα13 : α ^ 13 = 1 := by
    change PresentedGroup.mk _ (FreeGroup.of 0 ^ 13) = 1
    exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsPaperNegOne_def, gpAutRelatorsOne_def])
  calc α = (α ^ 2) ^ 6 * α := by rw [hα2, one_pow, one_mul]
    _ = α ^ (2 * 6 + 1) := by rw [← pow_mul, ← pow_succ]
    _ = α ^ 13 := rfl
    _ = 1 := hα13

private noncomputable def paperNegOneGP13_5Param :
    Bool × Bool → PresentedGroup (gpAutRelatorsPaperNegOne 13 5) :=
  fun p ↦
    (if p.1 then PresentedGroup.of 2 else 1) * (if p.2 then PresentedGroup.of 1 else 1)

private lemma paperNegOneGP13_5Param_surj :
    Function.Surjective paperNegOneGP13_5Param := by
  let G := PresentedGroup (gpAutRelatorsPaperNegOne 13 5)
  let β : G := PresentedGroup.of 1
  let γ : G := PresentedGroup.of 2
  have hα : PresentedGroup.of (rels := gpAutRelatorsPaperNegOne 13 5) 0 = 1 :=
    presentedGroup_paper_negOne_gp13_5_alpha_eq_one
  have hββ : β * β = 1 := by
    rw [← sq]
    change PresentedGroup.mk _ (FreeGroup.of 1 ^ 2) = 1
    exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsPaperNegOne_def, gpAutRelatorsOne_def])
  have hγγ : γ * γ = 1 := by
    rw [← sq]
    change PresentedGroup.mk _ (FreeGroup.of 2 ^ 2) = 1
    exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsPaperNegOne_def, gpAutRelatorsOne_def])
  have hβγ : β * γ = γ * β :=
    eq_of_mul_inv_eq_one
      (PresentedGroup.one_of_mem (by simp [gpAutRelatorsPaperNegOne_def, gpAutRelatorsOne_def]))
  have hc_mul (c₁ c₂ : Bool) :
      (if c₁ then γ else 1) * (if c₂ then γ else 1) = if xor c₁ c₂ then γ else 1 := by
    cases c₁ <;> cases c₂ <;> simp [hγγ]
  have hb_mul (b₁ b₂ : Bool) :
      (if b₁ then β else 1) * (if b₂ then β else 1) = if xor b₁ b₂ then β else 1 := by
    cases b₁ <;> cases b₂ <;> simp [hββ]
  have hbc_comm (b c : Bool) :
      (if b then β else 1) * (if c then γ else 1) =
        (if c then γ else 1) * (if b then β else 1) := by
    cases b <;> cases c <;> simp [hβγ]
  have hmul : ∀ p₁ p₂ : Bool × Bool,
      paperNegOneGP13_5Param p₁ * paperNegOneGP13_5Param p₂ =
        paperNegOneGP13_5Param (xor p₁.1 p₂.1, xor p₁.2 p₂.2) := by
    rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    change ((if c₁ then γ else 1) * (if b₁ then β else 1)) *
        ((if c₂ then γ else 1) * (if b₂ then β else 1)) =
      (if xor c₁ c₂ then γ else 1) * (if xor b₁ b₂ then β else 1)
    calc ((if c₁ then γ else 1) * (if b₁ then β else 1)) *
          ((if c₂ then γ else 1) * (if b₂ then β else 1))
        = (if c₁ then γ else 1) * ((if b₁ then β else 1) * (if c₂ then γ else 1)) *
            (if b₂ then β else 1) := by simp only [mul_assoc]
      _ = (if c₁ then γ else 1) * ((if c₂ then γ else 1) * (if b₁ then β else 1)) *
            (if b₂ then β else 1) := by rw [hbc_comm]
      _ = ((if c₁ then γ else 1) * (if c₂ then γ else 1)) *
            ((if b₁ then β else 1) * (if b₂ then β else 1)) := by simp only [mul_assoc]
      _ = (if xor c₁ c₂ then γ else 1) * (if xor b₁ b₂ then β else 1) := by
            rw [hc_mul, hb_mul]
  let H : Subgroup G :=
    { carrier := Set.range paperNegOneGP13_5Param
      one_mem' := ⟨(false, false), by simp [paperNegOneGP13_5Param]⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
        exact ⟨(xor p₁.1 p₂.1, xor p₁.2 p₂.2), (hmul p₁ p₂).symm⟩
      inv_mem' := by
        rintro _ ⟨p, rfl⟩
        have hsq : paperNegOneGP13_5Param p * paperNegOneGP13_5Param p = 1 := by
          rw [hmul]
          simp [paperNegOneGP13_5Param]
        rw [inv_eq_of_mul_eq_one_right hsq]
        exact ⟨p, rfl⟩ }
  have hH : H = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change PresentedGroup.of (rels := gpAutRelatorsPaperNegOne 13 5) 0 ∈ H
      rw [hα]
      exact H.one_mem
    · exact ⟨(false, true), by simp [paperNegOneGP13_5Param]⟩
    · exact ⟨(true, false), by simp [paperNegOneGP13_5Param]⟩
  intro x
  exact (hH ▸ Subgroup.mem_top x : x ∈ H)

/-- The literal presentation on `(13, 5)` has cardinality at most `4`. -/
theorem card_presentedGroup_paper_negOne_gp13_5_le_four :
    Nat.card (PresentedGroup (gpAutRelatorsPaperNegOne 13 5)) ≤ 4 := by
  calc Nat.card (PresentedGroup (gpAutRelatorsPaperNegOne 13 5))
      ≤ Nat.card (Bool × Bool) := Nat.card_le_card_of_surjective _ paperNegOneGP13_5Param_surj
    _ = 4 := by simp

private lemma paperNegOneGP13_5_rels_to_zmod2 :
    ∀ r ∈ gpAutRelatorsPaperNegOne 13 5,
      FreeGroup.lift
        ![(1 : Multiplicative (ZMod 2 × ZMod 2)),
          Multiplicative.ofAdd (0, 1),
          Multiplicative.ofAdd (1, 0)] r = 1 := by
  intro r hr
  rw [gpAutRelatorsPaperNegOne_def, gpAutRelatorsOne_def] at hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · apply Multiplicative.toAdd.injective; decide
  · apply Multiplicative.toAdd.injective; decide
  · simp
  · simp
  · apply Multiplicative.toAdd.injective; decide

/-- The literal presentation on `(13, 5)` collapses to a group of exact cardinality `4`. -/
theorem card_presentedGroup_paper_negOne_gp13_5_eq_four :
    Nat.card (PresentedGroup (gpAutRelatorsPaperNegOne 13 5)) = 4 := by
  let Φ := PresentedGroup.toGroup paperNegOneGP13_5_rels_to_zmod2
  have htoAdd : ∀ p : Bool × Bool,
      Multiplicative.toAdd (Φ (paperNegOneGP13_5Param p)) =
        ((if p.1 then (1 : ZMod 2) else 0), (if p.2 then (1 : ZMod 2) else 0)) := by
    rintro ⟨c, b⟩
    cases c <;> cases b <;>
      simp [paperNegOneGP13_5Param, Φ, Prod.ext_iff]
  have hinj : Function.Injective paperNegOneGP13_5Param := by
    rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ h
    have hΦ := congrArg (fun x ↦ Multiplicative.toAdd (Φ x)) h
    rw [htoAdd, htoAdd] at hΦ
    cases c₁ <;> cases b₁ <;> cases c₂ <;> cases b₂ <;>
      first | rfl | exact absurd hΦ (by decide)
  rw [← Nat.card_congr (Equiv.ofBijective paperNegOneGP13_5Param
    ⟨hinj, paperNegOneGP13_5Param_surj⟩)]
  simp

/-- Counterexample refuting the literal printed presentation for `k ^ 2 ≡ -1 (mod n)`:
the presented group on `(13, 5)` with `γ ^ 2 = 1` is not isomorphic to `Aut(GP(13, 5))`. -/
theorem aut_gp13_5_paper_presentation_false :
    ¬ Nonempty
      (PresentedGroup (gpAutRelatorsPaperNegOne 13 5) ≃*
        (generalizedPetersenGraph 13 5 ≃g generalizedPetersenGraph 13 5)) := by
  rintro ⟨e⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [card_aut_gp13_5] at hcard
  have hle := card_presentedGroup_paper_negOne_gp13_5_le_four
  omega

/-- Sharp repair on `(13, 5)`: replacing `γ ^ 2 = 1` by `γ ^ 2 = β` yields a group isomorphic
to `Aut(GP(13, 5))`. -/
theorem aut_gp13_5_repaired_presentation :
    Nonempty
      (PresentedGroup (gpAutRelatorsNegOneRepaired 13 5) ≃*
        (generalizedPetersenGraph 13 5 ≃g generalizedPetersenGraph 13 5)) := by
  obtain ⟨_, hk, hnk, hns, hneg1⟩ := gp13_5_satisfies_aut_b_hypotheses
  exact ⟨aut_gp_presentation_of_sq_neg_one hk hnk hns hneg1⟩

end AutPresentationErratum

/-! ### 2. Figure 3 Drawing `(30)` Erratum on `GP(7, 2)` -/

section GP72Fig3Erratum

/-- The full automorphism group of `GP(7, 2)` equals `gp72DihedralSubgroup`. -/
theorem gp72_aut_eq_dihedral : gp72DihedralSubgroup = ⊤ := by
  rw [gp72DihedralSubgroup_def, ← gpRot_def 7 2, ← gpDihedralSubgroup_def]
  exact gp_aut_eq_dihedralSubgroup_of_sq_ne (n := 7) (k := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma gp72_aut_orbit_eq_dihedral_orbit
    (c : (generalizedPetersenGraph 7 2).SwitchingClass) :
    MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2) c =
      MulAction.orbit gp72DihedralSubgroup c := by
  ext x
  simp only [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, gp72_aut_eq_dihedral ▸ Subgroup.mem_top φ⟩, hφ⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ.1, hφ⟩⟩

private lemma gp72_aut_orbitRel_iff
    (c₁ c₂ : (generalizedPetersenGraph 7 2).SwitchingClass) :
    MulAction.orbitRel (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (generalizedPetersenGraph 7 2).SwitchingClass c₁ c₂ ↔
      gp72OrbitId (gp72EquivFin256 c₁) = gp72OrbitId (gp72EquivFin256 c₂) := by
  rw [← gp72_orbitRel_iff c₁ c₂, MulAction.orbitRel_apply, MulAction.orbitRel_apply,
    gp72_aut_orbit_eq_dihedral_orbit]

/-- The literal 30th signed graph drawn on `GP(7, 2)` is switching isomorphic to `0`-indexed
`gp72Reps 14` (Figure 3 subfigure `(15)`). -/
theorem fig3_literal30_isSwitchingIso_rep14 :
    gp72Fig3Literal30.IsSwitchingIso (gp72Reps 14) :=
  gp72Fig3Literal30_isSwitchingIso_rep14

/-- The literal 30th signed graph drawn on `GP(7, 2)` is not switching isomorphic to the
corrected representative `gp72Reps 29`. -/
theorem fig3_literal30_not_isSwitchingIso_rep29 :
    ¬ gp72Fig3Literal30.IsSwitchingIso (gp72Reps 29) := by
  rw [switchingIso_iff_orbitRel, gp72_aut_orbitRel_iff,
    gp72EquivFin256_fig3Literal30, gp72EquivFin256_rep, gp72OrbitId_rep]
  decide

/-- Under the full automorphism group `Aut(GP(7, 2))`, the switching class of the literal 30th
drawing has orbit cardinality `14` (contradicting the printed orbit size `7`). -/
theorem card_aut_orbit_fig3_literal30 :
    Nat.card
      (MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Fig3Literal30⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) = 14 := by
  rw [gp72_aut_orbit_eq_dihedral_orbit, card_orbit_gp72Fig3Literal30]

/-- Under the full automorphism group `Aut(GP(7, 2))`, the switching class of the corrected
representative `gp72Reps 29` has orbit cardinality `7`. -/
theorem card_aut_orbit_gp72Reps_29 :
    Nat.card
      (MulAction.orbit (generalizedPetersenGraph 7 2 ≃g generalizedPetersenGraph 7 2)
        (⟦gp72Reps 29⟧ : (generalizedPetersenGraph 7 2).SwitchingClass)) = 7 := by
  rw [gp72_aut_orbit_eq_dihedral_orbit, card_orbit_gp72Reps]
  decide

/-- The corrected representative `gp72Reps 29` is not switching isomorphic to any of the other
`35` representatives on `GP(7, 2)`. -/
theorem gp72Reps_29_not_isSwitchingIso_of_ne (i : Fin 36) (hi : i ≠ 29) :
    ¬ (gp72Reps 29).IsSwitchingIso (gp72Reps i) := by
  rw [switchingIso_iff_orbitRel, gp72_aut_orbitRel_iff,
    gp72EquivFin256_rep, gp72EquivFin256_rep, gp72OrbitId_rep, gp72OrbitId_rep]
  exact hi.symm

end GP72Fig3Erratum

end Papers.arxiv_1909_06819
