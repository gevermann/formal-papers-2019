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

public import PaperLib.Combinatorics.SignedGraph.SimpleSwitching
public import PaperLib.Combinatorics.SignedGraph.SwitchingAction
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Automorphism
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Int.Order.Units
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Auxiliary Results for Signed Graphs on Specific Graphs

This module formalizes Sections 1 and 2 of Y. Bagheri, A. R. Moghaddamfar, and F. Ramezani,
*Concerning Some Properties of Signed Graphs Associated With Specific Graphs*
(`arXiv:1909.06819v1`), on canonical `SimpleGraph.SignedOn`, `SimpleGraph.SwitchingClass`,
`SimpleGraph.generalizedPetersenGraph`, and `PresentedGroup` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Switching equivalence, counting, and edge cuts (Section 1 & Section 2)**:
   * `switchingEquiv_iff_matrix_conj`: matrix conjugation equivalence (`main.tex:75`).
   * `nds_double_counting` & `lemma_nds`: double-counting identity
     `|S(Γ)| = |Ω_s(Γ)| * 2 ^ (n - 1)` and exact switching-class count `2 ^ (m + 1 - n)` for
     connected `Γ`.
   * `cor_cor1`: exact switching-class count `2 ^ (m + c - n)` for arbitrary finite `Γ`.
   * `lemma_HA` & `lemma_HA_iff_exists_edgeCut`: Zaslavsky's symmetric-difference edge-cut
     characterization.
2. **Generalized Petersen automorphism group presentations (Section 2, )**:
   * `gpSwapFun` & `gpSwapFun_isGraphIso_iff`: swap map criterion `k ^ 2 ≡ ±1 (mod n)`
     (`main.tex:199`).
   * `card_gpAut_of_sq_eq`: `|Aut(GP(n, k))| = 4 * n` for non-sporadic `(n, k)` with
     `k ^ 2 ≡ ±1 (mod n)`.
   * `gpAutRelatorsOne`, `gpAutRelatorsNegOneRepaired`, `gpAutRelatorsPaperNegOne`,
     `gpAutRelatorsDihedral`, and the three group presentations
     `aut_gp_presentation_of_sq_one`, `aut_gp_presentation_of_sq_neg_one`, and
     `aut_gp_presentation_of_sq_ne`.
3. **Automorphism group action on switching classes (Section 2.1)**:
   * `aut_signed_eq_inter`: `Aut(Σ) = Aut(Γ) ⊓ Aut(Σ⁺) = Aut(Γ) ⊓ Aut(Σ⁻) = Aut(Σ⁺) ⊓ Aut(Σ⁻)`
     (`main.tex:217`).
   * `switch_smul_comp_symm` & `switch_smul_eq_of_isSwitchingEquiv`: equivariance identity
     `(φ • sg₁).switch (θ ∘ φ.symm) = φ • sg₂`.
   * `switchingIso_iff_orbitRel` & `switchingIsoCount_eq_card_orbits`: switching-isomorphism
     orbit characterization.
   * `negGraph_smul_iso` & `nonempty_negGraph_smul_iso`: isomorphism
     `(φ • sg).negGraph ≃g sg.negGraph`.

## Main declarations

* `Papers.arxiv_1909_06819.switchingEquiv_iff_matrix_conj`,
  `Papers.arxiv_1909_06819.nds_double_counting`, `Papers.arxiv_1909_06819.lemma_nds`,
  `Papers.arxiv_1909_06819.lemma_nds_of_card_le`, `Papers.arxiv_1909_06819.cor_cor1`,
  `Papers.arxiv_1909_06819.cor_cor1_of_card_le`, `Papers.arxiv_1909_06819.lemma_HA`,
  `Papers.arxiv_1909_06819.lemma_HA_iff_exists_edgeCut`.
* `Papers.arxiv_1909_06819.gpSwapFun`,
  `Papers.arxiv_1909_06819.gpSwapFun_isGraphIso_iff`,
  `Papers.arxiv_1909_06819.gpAutRelatorsOne`,
  `Papers.arxiv_1909_06819.gpAutRelatorsNegOneRepaired`,
  `Papers.arxiv_1909_06819.gpAutRelatorsPaperNegOne`,
  `Papers.arxiv_1909_06819.gpAutRelatorsDihedral`,
  `Papers.arxiv_1909_06819.aut_gp_presentation_of_sq_one`,
  `Papers.arxiv_1909_06819.aut_gp_presentation_of_sq_neg_one`,
  `Papers.arxiv_1909_06819.aut_gp_presentation_of_sq_ne`.
* `Papers.arxiv_1909_06819.aut_signed_eq_inter`,
  `Papers.arxiv_1909_06819.switch_smul_comp_symm`,
  `Papers.arxiv_1909_06819.switch_smul_eq_of_isSwitchingEquiv`,
  `Papers.arxiv_1909_06819.switchingIso_iff_orbitRel`,
  `Papers.arxiv_1909_06819.switchingIsoCount_eq_card_orbits`,
  `Papers.arxiv_1909_06819.negGraph_smul_iso`,
  `Papers.arxiv_1909_06819.nonempty_negGraph_smul_iso`.

## Source correspondence

From `main.tex` (`arXiv:1909.06819v1`):
* Section 1 (`main.tex:75`): `switchingEquiv_iff_matrix_conj`.
* Section 2, Lemma (, `main.tex:113-136`): `nds_double_counting`, `lemma_nds`.
* Section 2, Corollary (, `main.tex:140-144`): `cor_cor1`.
* Section 2, Lemma (, `main.tex:146-148`): `lemma_HA`, `lemma_HA_iff_exists_edgeCut`.
* Section 2, Theorem (, `main.tex:196-208`): `gpSwapFun_isGraphIso_iff`,
  `card_gpAut_of_sq_eq`, `aut_gp_presentation_of_sq_one`, `aut_gp_presentation_of_sq_neg_one`,
  `aut_gp_presentation_of_sq_ne`.
* Section 2.1 (`main.tex:217`): `aut_signed_eq_inter`.
* Section 2.1, Equation (, `main.tex:222-235`): `switch_smul_comp_symm`,
  `switch_smul_eq_of_isSwitchingEquiv`.
* Section 2.1, Lemma (, `main.tex:237-249`): `switchingIso_iff_orbitRel`,
  `switchingIsoCount_eq_card_orbits`.
* Section 2.1, Lemma (, `main.tex:251-255`): `negGraph_smul_iso`,
  `nonempty_negGraph_smul_iso`.

## Formalization Notes

In `main.tex:204` ((b)), the case `k ^ 2 ≡ -1 (mod n)` is printed with the relator
`γ ^ 2 = 1` (`gpAutRelatorsPaperNegOne`), whereas `γ ^ 2 = β` (`gpAutRelatorsNegOneRepaired`)
is required (`aut_gp_presentation_of_sq_neg_one`). Also, in `lemma_nds` and `cor_cor1`, the
natural-number exponents `m + 1 - n` and `m + c - n` avoid `ℕ`-subtraction truncation on trees
and forests (`m < n`) while agreeing with `m - n + 1` and `m - n + c` whenever `n ≤ m`.
-/

public section

namespace Papers.arxiv_1909_06819

open SimpleGraph

/-! ### 1. Switching Equivalence Counting and Edge Cuts -/

section SwitchingCountingAndEdgeCuts

/-- Matrix conjugation characterization of switching equivalence (`main.tex:75`):
`sg₁` and `sg₂` are switching equivalent iff `A(sg₂) = D^θ A(sg₁) D^θ` for some `θ : V → ℤˣ`. -/
theorem switchingEquiv_iff_matrix_conj {V : Type*} {Γ : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj] (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsSwitchingEquiv sg₂ ↔
      ∃ θ : V → ℤˣ, sg₂.signedAdjMatrix =
        switchingDiagMatrix θ * sg₁.signedAdjMatrix * switchingDiagMatrix θ :=
  SignedOn.isSwitchingEquiv_iff_exists_matrix_conj

private noncomputable def connectedSignedOnEquiv {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) :
    let v₀ : V := hconn.nonempty.some
    Γ.SignedOn ≃ Γ.SwitchingClass × ({v : V // v ≠ v₀} → ℤˣ) := by
  classical
  let v₀ : V := hconn.nonempty.some
  let normSwitch : Γ.SignedOn → V → ℤˣ := fun sg ↦
    let θ₀ := (Quotient.exact (Quotient.out_eq (⟦sg⟧ : Γ.SwitchingClass))).choose
    fun v ↦ θ₀ v₀ * θ₀ v
  have hnorm_eq : ∀ sg : Γ.SignedOn, (Quotient.out (⟦sg⟧ : Γ.SwitchingClass)).switch
      (normSwitch sg) = sg := fun sg ↦ by
    let hspec := (Quotient.exact (Quotient.out_eq (⟦sg⟧ : Γ.SwitchingClass))).choose_spec
    have hsw : normSwitch sg =
        (Quotient.exact (Quotient.out_eq (⟦sg⟧ : Γ.SwitchingClass))).choose ∨
        normSwitch sg =
        -(Quotient.exact (Quotient.out_eq (⟦sg⟧ : Γ.SwitchingClass))).choose := by
      rcases Int.units_eq_one_or
          ((Quotient.exact (Quotient.out_eq (⟦sg⟧ : Γ.SwitchingClass))).choose v₀) with h1 | h1
      · left; ext v; simp [normSwitch, h1]
      · right; ext v; simp [normSwitch, h1]
    rcases hsw with h | h
    · rw [h]; exact hspec.symm
    · rw [h, SignedOn.switch_neg]; exact hspec.symm
  have hnorm_v₀ : ∀ sg : Γ.SignedOn, normSwitch sg v₀ = 1 := fun sg ↦ by
    simp [normSwitch, Int.units_mul_self]
  refine
    { toFun := fun sg ↦ (⟦sg⟧, fun v ↦ normSwitch sg v.1)
      invFun := fun p ↦ (Quotient.out p.1).switch (fun v ↦ if hv : v = v₀ then 1 else p.2 ⟨v, hv⟩)
      left_inv := fun sg ↦ by
        dsimp only
        have hfn : (fun v ↦ if hv : v = v₀ then (1 : ℤˣ) else normSwitch sg v) =
            normSwitch sg := by
          ext v; by_cases hv : v = v₀ <;> simp [hv, hnorm_v₀ sg]
        rw [hfn, hnorm_eq sg]
      right_inv := fun ⟨c, g⟩ ↦ ?_ }
  dsimp only
  let θg : V → ℤˣ := fun v ↦ if hv : v = v₀ then 1 else g ⟨v, hv⟩
  let sg := (Quotient.out c).switch θg
  have hmk : (⟦sg⟧ : Γ.SwitchingClass) = c :=
    (Quotient.sound (SignedOn.isSwitchingEquiv_symm ⟨θg, rfl⟩)).trans (Quotient.out_eq c)
  refine Prod.ext hmk (funext fun ⟨v, hv⟩ ↦ ?_)
  have hsw : (Quotient.out c).switch (normSwitch sg) = (Quotient.out c).switch θg := by
    have h := hnorm_eq sg
    rwa [hmk] at h
  rcases (SignedOn.switch_eq_switch_iff_of_connected hconn (Quotient.out c)
      (normSwitch sg) θg).mp hsw with hpos | hneg
  · exact (congrFun hpos v).symm.trans (dite_eq_right hv)
  · have hv0 := congrFun hneg v₀
    simp [θg, hnorm_v₀ sg] at hv0

/-- Explicit double-counting identity (, `main.tex:134-136`):
for a connected finite simple graph `Γ`, `|S(Γ)| = |Ω_s(Γ)| * 2 ^ (|V(Γ)| - 1)`. -/
theorem nds_double_counting {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (hconn : Γ.Connected) :
    Fintype.card Γ.SignedOn = Nat.card Γ.SwitchingClass * 2 ^ (Fintype.card V - 1) := by
  classical
  let v₀ : V := hconn.nonempty.some
  have hcard : Nat.card Γ.SignedOn =
      Nat.card Γ.SwitchingClass * Nat.card ({v : V // v ≠ v₀} → ℤˣ) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (connectedSignedOnEquiv hconn)
  have hsub : Fintype.card {v : V // v ≠ v₀} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun v : V ↦ v = v₀), Fintype.card_subtype_eq v₀]
  conv_lhs at hcard => rw [Nat.card_eq_fintype_card]
  rw [Nat.card_fun, @Nat.card_eq_fintype_card ℤˣ _,
    @Nat.card_eq_fintype_card {v : V // v ≠ v₀} _, Fintype.card_units_int, hsub] at hcard
  exact hcard

/-- Number of switching equivalence classes on a connected finite simple graph `Γ`
(, `main.tex:113-136`): `|Ω_s(Γ)| = 2 ^ (|E(Γ)| + 1 - |V(Γ)|)`. -/
theorem lemma_nds {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (hconn : Γ.Connected) :
    Nat.card Γ.SwitchingClass = 2 ^ (Γ.edgeFinset.card + 1 - Fintype.card V) := by
  classical
  have hdc := nds_double_counting Γ hconn
  rw [fintypeCard_signedOn] at hdc
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hle : Fintype.card V ≤ Γ.edgeFinset.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at h
  have hexp : Γ.edgeFinset.card =
      (Γ.edgeFinset.card + 1 - Fintype.card V) + (Fintype.card V - 1) := by omega
  rw [hexp, pow_add] at hdc
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) _) hdc.symm

/-- Non-tree specialization of `lemma_nds` matching `2 ^ (m - n + 1)` verbatim in `ℕ` whenever
`|V(Γ)| ≤ |E(Γ)|`. -/
theorem lemma_nds_of_card_le {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (hconn : Γ.Connected) (hle : Fintype.card V ≤ Γ.edgeFinset.card) :
    Nat.card Γ.SwitchingClass = 2 ^ (Γ.edgeFinset.card - Fintype.card V + 1) := by
  rw [lemma_nds Γ hconn, show Γ.edgeFinset.card + 1 - Fintype.card V =
    Γ.edgeFinset.card - Fintype.card V + 1 by omega]

/-- Number of switching equivalence classes on an arbitrary finite simple graph `Γ`
(, `main.tex:140-144`): `|Ω_s(Γ)| = 2 ^ (|E(Γ)| + c(Γ) - |V(Γ)|)`. -/
theorem cor_cor1 {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] :
    Nat.card Γ.SwitchingClass =
      2 ^ (Γ.edgeFinset.card + Nat.card Γ.ConnectedComponent - Fintype.card V) :=
  SimpleGraph.card_switchingClass

/-- Non-forest specialization of `cor_cor1` matching `2 ^ (m - n + c)` verbatim in `ℕ` whenever
`|V(Γ)| ≤ |E(Γ)|`. -/
theorem cor_cor1_of_card_le {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (hle : Fintype.card V ≤ Γ.edgeFinset.card) :
    Nat.card Γ.SwitchingClass =
      2 ^ (Γ.edgeFinset.card - Fintype.card V + Nat.card Γ.ConnectedComponent) := by
  rw [cor_cor1 Γ, show Γ.edgeFinset.card + Nat.card Γ.ConnectedComponent - Fintype.card V =
    Γ.edgeFinset.card - Fintype.card V + Nat.card Γ.ConnectedComponent by omega]

/-- Zaslavsky's edge-cut characterization (, `main.tex:146-148`): two signed graphs
on `Γ` are switching equivalent iff the symmetric difference of their negative edge sets is an
edge cut of `Γ`. -/
theorem lemma_HA {V : Type*} {Γ : SimpleGraph V} (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsSwitchingEquiv sg₂ ↔
      (Graph.ofSimpleGraph Γ).IsEdgeCut (symmDiff sg₁.negEdgeSet sg₂.negEdgeSet) :=
  SignedOn.isSwitchingEquiv_iff_isEdgeCut sg₁ sg₂

/-- Explicit vertex-cut form of `lemma_HA`. -/
theorem lemma_HA_iff_exists_edgeCut {V : Type*} {Γ : SimpleGraph V} (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsSwitchingEquiv sg₂ ↔
      ∃ S : Set V, symmDiff sg₁.negEdgeSet sg₂.negEdgeSet = (Graph.ofSimpleGraph Γ).edgeCut S := by
  rw [lemma_HA sg₁ sg₂, Graph.isEdgeCut_iff]
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨S, hS.symm⟩, fun ⟨S, hS⟩ ↦ ⟨S, hS.symm⟩⟩

end SwitchingCountingAndEdgeCuts

/-! ### 2. Generalized Petersen Automorphism Group Presentations -/

section GeneralizedPetersenAut

/-- The vertex-level inner-outer swap map `γ : (0, j) ↦ (1, k * j)`, `(1, j) ↦ (0, k * j)`
on `ZMod n ⊕ ZMod n` (`main.tex:198`). -/
def gpSwapFun (n k : ℕ) : ZMod n ⊕ ZMod n → ZMod n ⊕ ZMod n :=
  Sum.elim (fun j ↦ .inr ((k : ZMod n) * j)) (fun j ↦ .inl ((k : ZMod n) * j))

/-- Definitional unfolding of `gpSwapFun`. -/
theorem gpSwapFun_def (n k : ℕ) :
    gpSwapFun n k =
      Sum.elim (fun j ↦ .inr ((k : ZMod n) * j)) (fun j ↦ .inl ((k : ZMod n) * j)) := by rfl

@[simp]
theorem gpSwapFun_inl (n k : ℕ) (j : ZMod n) :
    gpSwapFun n k (.inl j) = .inr ((k : ZMod n) * j) := by rfl

@[simp]
theorem gpSwapFun_inr (n k : ℕ) (j : ZMod n) :
    gpSwapFun n k (.inr j) = .inl ((k : ZMod n) * j) := by rfl

/-- Swap automorphism criterion (`main.tex:199`): `gpSwapFun n k` is realized by an automorphism of
`GP(n, k)` if and only if `k ^ 2 ≡ 1 (mod n)` or `k ^ 2 ≡ -1 (mod n)`. -/
theorem gpSwapFun_isGraphIso_iff {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (∃ φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k,
        ⇑φ = gpSwapFun n k) ↔
      ((k : ZMod n) ^ 2 = 1 ∨ (k : ZMod n) ^ 2 = -1) := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hadj : (generalizedPetersenGraph n k).Adj (.inr 0) (.inr (k : ZMod n)) := by
      simpa using generalizedPetersenGraph_adj_inner_add hk hnk 0
    rw [← φ.map_adj_iff] at hadj
    have h0 : φ (.inr 0) = .inl 0 := by simpa using congrFun hφ (.inr 0)
    have hk2 : φ (.inr (k : ZMod n)) = .inl ((k : ZMod n) ^ 2) := by
      simpa [sq] using congrFun hφ (.inr (k : ZMod n))
    rw [h0, hk2, generalizedPetersenGraph_adj_inl_inl] at hadj
    rcases hadj.2 with h1 | h1
    · exact Or.inl (by simpa using h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1.symm)
  · intro hsq
    exact ⟨gpSwap n k hsq, by rw [gpSwap_def, gpSwapFun_def]⟩

private lemma gpDihedralSubgroup_map_zero {n k : ℕ} (hn : 3 ≤ n)
    {g : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k}
    (hg : g ∈ gpDihedralSubgroup n k) :
    (∃ j : ZMod n, g (.inl 0) = .inl j) ∧ (∃ j : ZMod n, g (.inr 0) = .inr j) := by
  let x := (gpDihedralSubgroupMulEquiv hn k).symm ⟨g, hg⟩
  have hx : g = (gpDihedralSubgroupMulEquiv hn k x).1 :=
    (congrArg Subtype.val ((gpDihedralSubgroupMulEquiv hn k).apply_symm_apply ⟨g, hg⟩)).symm
  rw [hx]
  cases x with
  | r i =>
    rw [gpDihedralSubgroupMulEquiv_apply_r]
    exact ⟨⟨0 + i, by simp⟩, ⟨0 + i, by simp⟩⟩
  | sr i =>
    rw [gpDihedralSubgroupMulEquiv_apply_sr]
    exact ⟨⟨-(0 + i), by simp [RelIso.mul_apply]⟩, ⟨-(0 + i), by simp [RelIso.mul_apply]⟩⟩

private noncomputable def gpAutSwapEquiv {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k)
    (hsq : (k : ZMod n) ^ 2 = 1 ∨ (k : ZMod n) ^ 2 = -1) :
    Bool × DihedralGroup n ≃
      (generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k) := by
  have hn : 3 ≤ n := by omega
  let D := gpDihedralSubgroup n k
  let γ := gpSwap n k hsq
  let r₀ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k :=
    if (k : ZMod n) ^ 2 = 1 then 1 else gpReflect n k
  have hr₀_mem : r₀ ∈ D := by
    dsimp [r₀]; split_ifs
    · exact D.one_mem
    · exact gpReflect_mem_gpDihedralSubgroup n k
  have hγγ : γ * γ = r₀ := by
    rw [← sq]
    by_cases h1 : (k : ZMod n) ^ 2 = 1
    · simpa [r₀, h1] using gpSwap_sq_of_sq_one hsq h1
    · simpa [r₀, h1] using gpSwap_sq_of_sq_neg_one hsq (hsq.resolve_left h1)
  have hγ_inv : γ⁻¹ = r₀ * γ := by
    change (gpSwap n k hsq).symm = r₀ * gpSwap n k hsq
    by_cases h1 : (k : ZMod n) ^ 2 = 1
    · simp only [r₀, h1, ↓reduceIte, one_mul]
      exact gpSwap_symm_of_sq_one hsq h1
    · simp only [r₀, h1, ↓reduceIte]
      exact gpSwap_symm_of_sq_neg_one hsq (hsq.resolve_left h1)
  let K : Subgroup (generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k) :=
    { carrier := {d | ∃ d' ∈ D, γ * d = d' * γ}
      one_mem' := ⟨1, D.one_mem, by simp⟩
      mul_mem' := by
        rintro d₁ d₂ ⟨d₁', hd₁', h₁⟩ ⟨d₂', hd₂', h₂⟩
        refine ⟨d₁' * d₂', D.mul_mem hd₁' hd₂', ?_⟩
        calc γ * (d₁ * d₂) = (γ * d₁) * d₂ := (mul_assoc _ _ _).symm
          _ = (d₁' * γ) * d₂ := by rw [h₁]
          _ = d₁' * (γ * d₂) := mul_assoc _ _ _
          _ = d₁' * (d₂' * γ) := by rw [h₂]
          _ = (d₁' * d₂') * γ := (mul_assoc _ _ _).symm
      inv_mem' := by
        rintro d ⟨d', hd', h⟩
        refine ⟨d'⁻¹, D.inv_mem hd', ?_⟩
        calc γ * d⁻¹ = d'⁻¹ * ((d' * γ) * d⁻¹) := by simp [mul_assoc]
          _ = d'⁻¹ * ((γ * d) * d⁻¹) := by rw [h]
          _ = d'⁻¹ * γ := by simp [mul_assoc] }
  have hDK : D ≤ K := by
    change gpDihedralSubgroup n k ≤ K
    rw [gpDihedralSubgroup_def, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨(gpRot n k) ^ k, D.pow_mem (gpRot_mem_gpDihedralSubgroup n k) k,
        gpSwap_mul_gpRot n k hsq⟩
    · exact ⟨gpReflect n k, gpReflect_mem_gpDihedralSubgroup n k, gpSwap_mul_gpReflect n k hsq⟩
  let H : Subgroup (generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k) :=
    { carrier := {g | g ∈ D ∨ ∃ h ∈ D, g = h * γ}
      one_mem' := Or.inl D.one_mem
      mul_mem' := by
        rintro g₁ g₂ (hg₁ | ⟨h₁, hh₁, rfl⟩) (hg₂ | ⟨h₂, hh₂, rfl⟩)
        · exact Or.inl (D.mul_mem hg₁ hg₂)
        · exact Or.inr ⟨g₁ * h₂, D.mul_mem hg₁ hh₂, (mul_assoc _ _ _).symm⟩
        · obtain ⟨g₂', hg₂', heq⟩ := hDK hg₂
          exact Or.inr ⟨h₁ * g₂', D.mul_mem hh₁ hg₂', by rw [mul_assoc, heq, ← mul_assoc]⟩
        · obtain ⟨h₂', hh₂', heq⟩ := hDK hh₂
          refine Or.inl ?_
          have hmul : (h₁ * γ) * (h₂ * γ) = h₁ * h₂' * r₀ := by
            calc (h₁ * γ) * (h₂ * γ) = h₁ * (γ * h₂) * γ := by simp only [mul_assoc]
              _ = h₁ * (h₂' * γ) * γ := by rw [heq]
              _ = h₁ * h₂' * (γ * γ) := by simp only [mul_assoc]
              _ = h₁ * h₂' * r₀ := by rw [hγγ]
          rw [hmul]
          exact D.mul_mem (D.mul_mem hh₁ hh₂') hr₀_mem
      inv_mem' := by
        rintro g (hg | ⟨h, hh, rfl⟩)
        · exact Or.inl (D.inv_mem hg)
        · obtain ⟨h', hh', heq⟩ := hDK (D.inv_mem hh)
          refine Or.inr ⟨r₀ * h', D.mul_mem hr₀_mem hh', ?_⟩
          calc (h * γ)⁻¹ = γ⁻¹ * h⁻¹ := mul_inv_rev h γ
            _ = (r₀ * γ) * h⁻¹ := by rw [hγ_inv]
            _ = r₀ * (γ * h⁻¹) := mul_assoc _ _ _
            _ = r₀ * (h' * γ) := by rw [heq]
            _ = (r₀ * h') * γ := (mul_assoc _ _ _).symm }
  have hH_top : H = ⊤ := by
    rw [eq_top_iff, ← gp_aut_closure_eq_top_of_sq_eq hk hnk hns hsq, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact Or.inl (gpRot_mem_gpDihedralSubgroup n k)
    · exact Or.inl (gpReflect_mem_gpDihedralSubgroup n k)
    · exact Or.inr ⟨1, D.one_mem, (one_mul _).symm⟩
  let f : Bool × DihedralGroup n →
      (generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k) :=
    fun p ↦ if p.1 then (gpDihedralSubgroupMulEquiv hn k p.2).1 * γ else
      (gpDihedralSubgroupMulEquiv hn k p.2).1
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, d₁⟩ ⟨b₂, d₂⟩ h
    cases b₁ <;> cases b₂
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact Prod.ext rfl ((gpDihedralSubgroupMulEquiv hn k).injective (Subtype.ext h))
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨j₁, hj₁⟩ := (gpDihedralSubgroup_map_zero hn
        (gpDihedralSubgroupMulEquiv hn k d₁).2).1
      obtain ⟨j₂, hj₂⟩ := (gpDihedralSubgroup_map_zero hn
        (gpDihedralSubgroupMulEquiv hn k d₂).2).2
      have h0 := congrArg (fun φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k ↦
        φ (.inl 0)) h
      simp only [RelIso.mul_apply, γ, gpSwap_apply_inl, mul_zero] at h0
      rw [hj₁, hj₂] at h0; cases h0
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨j₁, hj₁⟩ := (gpDihedralSubgroup_map_zero hn
        (gpDihedralSubgroupMulEquiv hn k d₁).2).2
      obtain ⟨j₂, hj₂⟩ := (gpDihedralSubgroup_map_zero hn
        (gpDihedralSubgroupMulEquiv hn k d₂).2).1
      have h0 := congrArg (fun φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k ↦
        φ (.inl 0)) h
      simp only [RelIso.mul_apply, γ, gpSwap_apply_inl, mul_zero] at h0
      rw [hj₁, hj₂] at h0; cases h0
    · simp only [f, ↓reduceIte] at h
      exact Prod.ext rfl ((gpDihedralSubgroupMulEquiv hn k).injective
        (Subtype.ext (mul_right_cancel h)))
  have hf_surj : Function.Surjective f := fun φ ↦ by
    rcases (hH_top ▸ Subgroup.mem_top φ : φ ∈ H) with hφ | ⟨h, hh, rfl⟩
    · exact ⟨(false, (gpDihedralSubgroupMulEquiv hn k).symm ⟨φ, hφ⟩), by simp [f]⟩
    · exact ⟨(true, (gpDihedralSubgroupMulEquiv hn k).symm ⟨h, hh⟩), by simp [f]⟩
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

/-- Cardinality of `Aut(GP(n, k))` in the non-sporadic swap case (`k ^ 2 ≡ ±1 (mod n)`):
`|Aut(GP(n, k))| = 4 * n`. -/
theorem card_gpAut_of_sq_eq {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k)
    (hsq : (k : ZMod n) ^ 2 = 1 ∨ (k : ZMod n) ^ 2 = -1) :
    Nat.card (generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k) = 4 * n := by
  have : NeZero n := ⟨by omega⟩
  rw [← Nat.card_congr (gpAutSwapEquiv hk hnk hns hsq), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_bool, DihedralGroup.nat_card]
  ring

/-- Presentation relator set ((a), `main.tex:202`) for `k ^ 2 ≡ 1 (mod n)`:
`⟨α, β, γ | α^n = β^2 = γ^2 = 1, αβ = βα⁻¹, αγ = γα^k, βγ = γβ⟩`. -/
def gpAutRelatorsOne (n k : ℕ) : Set (FreeGroup (Fin 3)) :=
  { FreeGroup.of 0 ^ n,
    FreeGroup.of 1 ^ 2,
    FreeGroup.of 2 ^ 2,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹)⁻¹,
    FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 2 * (FreeGroup.of 0) ^ k)⁻¹,
    FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.of 2 * FreeGroup.of 1)⁻¹ }

/-- Definitional unfolding of `gpAutRelatorsOne`. -/
theorem gpAutRelatorsOne_def (n k : ℕ) :
    gpAutRelatorsOne n k =
      { FreeGroup.of 0 ^ n,
        FreeGroup.of 1 ^ 2,
        FreeGroup.of 2 ^ 2,
        FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹)⁻¹,
        FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 2 * (FreeGroup.of 0) ^ k)⁻¹,
        FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.of 2 * FreeGroup.of 1)⁻¹ } := by rfl

/-- Repaired presentation relator set ((b), `main.tex:204`) for
`k ^ 2 ≡ -1 (mod n)`:
`⟨α, β, γ | α^n = β^2 = 1, γ^2 = β, αβ = βα⁻¹, αγ = γα^k, βγ = γβ⟩`. -/
def gpAutRelatorsNegOneRepaired (n k : ℕ) : Set (FreeGroup (Fin 3)) :=
  { FreeGroup.of 0 ^ n,
    FreeGroup.of 1 ^ 2,
    FreeGroup.of 2 ^ 2 * (FreeGroup.of 1)⁻¹,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹)⁻¹,
    FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 2 * (FreeGroup.of 0) ^ k)⁻¹,
    FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.of 2 * FreeGroup.of 1)⁻¹ }

/-- Definitional unfolding of `gpAutRelatorsNegOneRepaired`. -/
theorem gpAutRelatorsNegOneRepaired_def (n k : ℕ) :
    gpAutRelatorsNegOneRepaired n k =
      { FreeGroup.of 0 ^ n,
        FreeGroup.of 1 ^ 2,
        FreeGroup.of 2 ^ 2 * (FreeGroup.of 1)⁻¹,
        FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹)⁻¹,
        FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 2 * (FreeGroup.of 0) ^ k)⁻¹,
        FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.of 2 * FreeGroup.of 1)⁻¹ } := by rfl

/-- Literal relator set printed in `main.tex:204` ((b)) for `k ^ 2 ≡ -1 (mod n)`,
which states `γ ^ 2 = 1` instead of `γ ^ 2 = β`. -/
def gpAutRelatorsPaperNegOne (n k : ℕ) : Set (FreeGroup (Fin 3)) :=
  gpAutRelatorsOne n k

/-- Definitional unfolding of `gpAutRelatorsPaperNegOne`. -/
theorem gpAutRelatorsPaperNegOne_def (n k : ℕ) :
    gpAutRelatorsPaperNegOne n k = gpAutRelatorsOne n k := by rfl

/-- Dihedral presentation relator set ((c), `main.tex:206`) for
`k ^ 2 ≢ ±1 (mod n)`: `⟨α, β | α^n = β^2 = 1, αβ = βα⁻¹⟩`. -/
def gpAutRelatorsDihedral (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  { FreeGroup.of 0 ^ n,
    FreeGroup.of 1 ^ 2,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹)⁻¹ }

/-- Definitional unfolding of `gpAutRelatorsDihedral`. -/
theorem gpAutRelatorsDihedral_def (n : ℕ) :
    gpAutRelatorsDihedral n =
      { FreeGroup.of 0 ^ n,
        FreeGroup.of 1 ^ 2,
        FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹)⁻¹ } := by rfl

private lemma pow_mod_eq_pow {G : Type*} [Group G] {a : G} {n : ℕ} (han : a ^ n = 1) (m : ℕ) :
    a ^ m = a ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, han, one_pow, one_mul]

private lemma inv_eq_pow_sub_one {G : Type*} [Group G] {a : G} {n : ℕ} (hn : 1 ≤ n)
    (han : a ^ n = 1) : a⁻¹ = a ^ (n - 1) := by
  refine inv_eq_of_mul_eq_one_right ?_
  calc a * a ^ (n - 1) = a ^ 1 * a ^ (n - 1) := by rw [pow_one]
    _ = a ^ (1 + (n - 1)) := (pow_add a 1 (n - 1)).symm
    _ = 1 := by rw [show 1 + (n - 1) = n by omega, han]

private lemma pow_mul_comm_reflect {G : Type*} [Group G] {a b : G} (hab : a * b = b * a⁻¹)
    (m : ℕ) : a ^ m * b = b * (a⁻¹) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc a ^ (m + 1) * b = a ^ m * (a * b) := by rw [pow_succ, mul_assoc]
      _ = a ^ m * (b * a⁻¹) := by rw [hab]
      _ = (a ^ m * b) * a⁻¹ := (mul_assoc _ _ _).symm
      _ = (b * (a⁻¹) ^ m) * a⁻¹ := by rw [ih]
      _ = b * (a⁻¹) ^ (m + 1) := by rw [mul_assoc, ← pow_succ]

private lemma surjective_of_closed_gen {G α : Type*} [Group G] (f : α → G)
    (h1 : (1 : G) ∈ Set.range f) {gens : Set G} (hgen : Subgroup.closure gens = ⊤)
    (hmul : ∀ g ∈ gens, ∀ s ∈ Set.range f, g * s ∈ Set.range f)
    (hinv : ∀ g ∈ gens, ∀ s ∈ Set.range f, g⁻¹ * s ∈ Set.range f) :
    Function.Surjective f := by
  let S := Set.range f
  let H : Subgroup G :=
    { carrier := {w | (∀ s ∈ S, w * s ∈ S) ∧ (∀ s ∈ S, w⁻¹ * s ∈ S)}
      one_mem' := ⟨fun s hs ↦ by simpa using hs, fun s hs ↦ by simpa using hs⟩
      mul_mem' := by
        rintro w₁ w₂ ⟨h₁, h₁i⟩ ⟨h₂, h₂i⟩
        exact ⟨fun s hs ↦ by rw [mul_assoc]; exact h₁ _ (h₂ s hs),
          fun s hs ↦ by rw [mul_inv_rev, mul_assoc]; exact h₂i _ (h₁i s hs)⟩
      inv_mem' := by
        rintro w ⟨h, hi⟩
        exact ⟨hi, fun s hs ↦ by simpa using h s hs⟩ }
  have hH_top : H = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    exact fun g hg ↦ ⟨hmul g hg, hinv g hg⟩
  intro w
  have hw : w * 1 ∈ S := (hH_top ▸ Subgroup.mem_top w : w ∈ H).1 1 h1
  rwa [mul_one] at hw

private lemma card_le_two_mul_of_gens {G : Type*} [Group G] {n : ℕ} (hn : 1 ≤ n)
    {a b : G} (han : a ^ n = 1) (hb2 : b ^ 2 = 1) (hab : a * b = b * a⁻¹)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    Finite G ∧ Nat.card G ≤ 2 * n := by
  have ha_inv : a⁻¹ = a ^ (n - 1) := inv_eq_pow_sub_one hn han
  have hbb : b * b = 1 := by rwa [← sq]
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
  have ha_inv_b : a⁻¹ * b = b * a := by
    calc a⁻¹ * b = a⁻¹ * (b * a⁻¹) * a := by rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
      _ = a⁻¹ * (a * b) * a := by rw [hab]
      _ = b * a := by rw [← mul_assoc a⁻¹, inv_mul_cancel, one_mul]
  let f : Bool × Fin n → G := fun p ↦ (if p.1 then b else 1) * a ^ p.2.val
  have h1 : (1 : G) ∈ Set.range f := ⟨(false, ⟨0, by omega⟩), by simp [f]⟩
  have hS_a : ∀ s ∈ Set.range f, a * s ∈ Set.range f := by
    rintro _ ⟨⟨e, i⟩, rfl⟩
    cases e
    · refine ⟨(false, ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩), (?_ : _ = f _).symm⟩
      dsimp [f]; rw [one_mul, one_mul, ← pow_succ', pow_mod_eq_pow han]
    · refine ⟨(true, ⟨(n - 1 + i.val) % n, Nat.mod_lt _ (by omega)⟩), (?_ : _ = f _).symm⟩
      dsimp [f]
      calc a * (b * a ^ i.val) = (a * b) * a ^ i.val := (mul_assoc _ _ _).symm
        _ = (b * a⁻¹) * a ^ i.val := by rw [hab]
        _ = b * (a ^ (n - 1) * a ^ i.val) := by rw [ha_inv, mul_assoc]
        _ = b * a ^ ((n - 1 + i.val) % n) := by rw [← pow_add, pow_mod_eq_pow han]
  have hS_a_inv : ∀ s ∈ Set.range f, a⁻¹ * s ∈ Set.range f := by
    rintro _ ⟨⟨e, i⟩, rfl⟩
    cases e
    · refine ⟨(false, ⟨(n - 1 + i.val) % n, Nat.mod_lt _ (by omega)⟩), (?_ : _ = f _).symm⟩
      dsimp [f]; rw [one_mul, one_mul, ha_inv, ← pow_add, pow_mod_eq_pow han]
    · refine ⟨(true, ⟨(1 + i.val) % n, Nat.mod_lt _ (by omega)⟩), (?_ : _ = f _).symm⟩
      dsimp [f]
      calc a⁻¹ * (b * a ^ i.val) = (a⁻¹ * b) * a ^ i.val := (mul_assoc _ _ _).symm
        _ = (b * a) * a ^ i.val := by rw [ha_inv_b]
        _ = b * (a ^ 1 * a ^ i.val) := by rw [mul_assoc, pow_one]
        _ = b * a ^ ((1 + i.val) % n) := by rw [← pow_add, pow_mod_eq_pow han]
  have hS_b : ∀ s ∈ Set.range f, b * s ∈ Set.range f := by
    rintro _ ⟨⟨e, i⟩, rfl⟩
    cases e
    · exact ⟨(true, i), by simp [f]⟩
    · exact ⟨(false, i), by simp [f, ← mul_assoc, hbb]⟩
  have hf_surj : Function.Surjective f := by
    refine surjective_of_closed_gen f h1 hgen ?_ ?_
    · rintro g (rfl | rfl)
      · exact hS_a
      · exact hS_b
    · rintro g (rfl | rfl)
      · exact hS_a_inv
      · rw [hb_inv]; exact hS_b
  refine ⟨Finite.of_surjective f hf_surj, ?_⟩
  calc Nat.card G ≤ Nat.card (Bool × Fin n) := Nat.card_le_card_of_surjective f hf_surj
    _ = 2 * n := by simp

private lemma card_le_four_mul_of_gens {G : Type*} [Group G] {n k : ℕ} (hk : k < n)
    {a b c : G} (han : a ^ n = 1) (hb2 : b ^ 2 = 1) (hc2 : c ^ 2 = 1 ∨ c ^ 2 = b)
    (hab : a * b = b * a⁻¹) (hac : a * c = c * a ^ k) (hbc : b * c = c * b)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤) :
    Finite G ∧ Nat.card G ≤ 4 * n := by
  have hn : 1 ≤ n := by omega
  have ha_inv : a⁻¹ = a ^ (n - 1) := inv_eq_pow_sub_one hn han
  have hbb : b * b = 1 := by rwa [← sq]
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
  have ha_inv_c : a⁻¹ * c = c * a ^ (n - k) := by
    have hkn : a ^ k * a ^ (n - k) = 1 := by
      rw [← pow_add, show k + (n - k) = n by omega, han]
    calc a⁻¹ * c = a⁻¹ * (c * (a ^ k * a ^ (n - k))) := by rw [hkn, mul_one]
      _ = a⁻¹ * ((c * a ^ k) * a ^ (n - k)) := by rw [← mul_assoc c]
      _ = a⁻¹ * ((a * c) * a ^ (n - k)) := by rw [hac]
      _ = (a⁻¹ * a) * (c * a ^ (n - k)) := by simp only [mul_assoc]
      _ = c * a ^ (n - k) := by simp
  have hpow_b : ∀ m : ℕ, a ^ m * b = b * a ^ ((n - 1) * m) := fun m ↦ by
    rw [pow_mul_comm_reflect hab m, ha_inv, ← pow_mul]
  let f : Bool × Bool × Fin n → G :=
    fun p ↦ (if p.1 then c else 1) * (if p.2.1 then b else 1) * a ^ p.2.2.val
  have h1 : (1 : G) ∈ Set.range f := ⟨(false, false, ⟨0, by omega⟩), by simp [f]⟩
  have hmove_pow : ∀ (d e : Bool) (m i : ℕ),
      (if d then c else 1) * a ^ m * (if e then b else 1) * a ^ i ∈ Set.range f := by
    intro d e m i
    cases e
    · refine ⟨(d, false, ⟨(m + i) % n, Nat.mod_lt _ (by omega)⟩), (?_ : _ = f _).symm⟩
      dsimp [f]
      simp only [mul_one, mul_assoc, ← pow_add]
      rw [pow_mod_eq_pow han (m + i)]
    · refine ⟨(d, true, ⟨((n - 1) * m + i) % n, Nat.mod_lt _ (by omega)⟩), (?_ : _ = f _).symm⟩
      dsimp [f]
      calc (if d then c else 1) * a ^ m * b * a ^ i
          = (if d then c else 1) * (a ^ m * b) * a ^ i := by simp only [mul_assoc]
        _ = (if d then c else 1) * (b * a ^ ((n - 1) * m)) * a ^ i := by rw [hpow_b m]
        _ = (if d then c else 1) * b * (a ^ ((n - 1) * m) * a ^ i) := by simp only [mul_assoc]
        _ = (if d then c else 1) * b * a ^ (((n - 1) * m + i) % n) := by
            rw [← pow_add, pow_mod_eq_pow han]
  have hS_a : ∀ s ∈ Set.range f, a * s ∈ Set.range f := by
    rintro _ ⟨⟨d, e, i⟩, rfl⟩
    cases d
    · have h := hmove_pow false e 1 i.val
      rwa [show a * ((if false then c else 1) * (if e then b else 1) * a ^ i.val) =
        (if false then c else 1) * a ^ 1 * (if e then b else 1) * a ^ i.val by
        simp [pow_one, mul_assoc]]
    · have h := hmove_pow true e k i.val
      rwa [show a * ((if true then c else 1) * (if e then b else 1) * a ^ i.val) =
        (if true then c else 1) * a ^ k * (if e then b else 1) * a ^ i.val by
        simp only [↓reduceIte, ← mul_assoc, hac]]
  have hS_a_inv : ∀ s ∈ Set.range f, a⁻¹ * s ∈ Set.range f := by
    rintro _ ⟨⟨d, e, i⟩, rfl⟩
    cases d
    · have h := hmove_pow false e (n - 1) i.val
      rwa [show a⁻¹ * ((if false then c else 1) * (if e then b else 1) * a ^ i.val) =
        (if false then c else 1) * a ^ (n - 1) * (if e then b else 1) * a ^ i.val by
        simp [ha_inv, mul_assoc]]
    · have h := hmove_pow true e (n - k) i.val
      rwa [show a⁻¹ * ((if true then c else 1) * (if e then b else 1) * a ^ i.val) =
        (if true then c else 1) * a ^ (n - k) * (if e then b else 1) * a ^ i.val by
        simp only [↓reduceIte, ← mul_assoc, ha_inv_c]]
  have hS_b : ∀ s ∈ Set.range f, b * s ∈ Set.range f := by
    rintro _ ⟨⟨d, e, i⟩, rfl⟩
    cases d <;> cases e
    · exact ⟨(false, true, i), by simp [f]⟩
    · exact ⟨(false, false, i), by simp [f, ← mul_assoc, hbb]⟩
    · refine ⟨(true, true, i), (?_ : _ = f _).symm⟩
      dsimp [f]; simp only [mul_one, ← mul_assoc, hbc]
    · refine ⟨(true, false, i), (?_ : _ = f _).symm⟩
      dsimp [f]; simp only [mul_one]
      calc b * (c * b * a ^ i.val) = ((b * c) * b) * a ^ i.val := by simp only [mul_assoc]
        _ = ((c * b) * b) * a ^ i.val := by rw [hbc]
        _ = c * a ^ i.val := by rw [mul_assoc c b b, hbb, mul_one]
  have hS_c : ∀ s ∈ Set.range f, c * s ∈ Set.range f := by
    rintro _ ⟨⟨d, e, i⟩, rfl⟩
    cases d
    · exact ⟨(true, e, i), by simp [f, mul_assoc]⟩
    · have hcc : c * c = 1 ∨ c * c = b := by simpa [sq] using hc2
      rcases hcc with h1c | hb
      · refine ⟨(false, e, i), (?_ : _ = f _).symm⟩
        dsimp [f]; simp only [one_mul]
        calc c * (c * (if e then b else 1) * a ^ i.val)
            = (c * c) * ((if e then b else 1) * a ^ i.val) := by simp only [mul_assoc]
          _ = (if e then b else 1) * a ^ i.val := by rw [h1c, one_mul]
      · cases e
        · refine ⟨(false, true, i), (?_ : _ = f _).symm⟩
          dsimp [f]; simp only [mul_one, one_mul, ← mul_assoc, hb]
        · refine ⟨(false, false, i), (?_ : _ = f _).symm⟩
          dsimp [f]; simp only [one_mul]
          calc c * (c * b * a ^ i.val) = ((c * c) * b) * a ^ i.val := by simp only [mul_assoc]
            _ = a ^ i.val := by rw [hb, hbb, one_mul]
  have hS_c_inv : ∀ s ∈ Set.range f, c⁻¹ * s ∈ Set.range f := by
    rcases hc2 with h1c | hb
    · rw [inv_eq_of_mul_eq_one_right (by rwa [← sq])]
      exact hS_c
    · have hc_inv : c⁻¹ = b * c := inv_eq_of_mul_eq_one_right (by
        calc c * (b * c) = (c * b) * c := (mul_assoc _ _ _).symm
          _ = (b * c) * c := by rw [← hbc]
          _ = b * (c * c) := mul_assoc _ _ _
          _ = b * b := by rw [← sq, hb]
          _ = 1 := hbb)
      intro s hs
      rw [hc_inv, mul_assoc]
      exact hS_b _ (hS_c s hs)
  have hf_surj : Function.Surjective f := by
    refine surjective_of_closed_gen f h1 hgen ?_ ?_
    · rintro g (rfl | rfl | rfl)
      · exact hS_a
      · exact hS_b
      · exact hS_c
    · rintro g (rfl | rfl | rfl)
      · exact hS_a_inv
      · rw [hb_inv]; exact hS_b
      · exact hS_c_inv
  refine ⟨Finite.of_surjective f hf_surj, ?_⟩
  calc Nat.card G ≤ Nat.card (Bool × Bool × Fin n) := Nat.card_le_card_of_surjective f hf_surj
    _ = 4 * n := by simp; ring

private lemma presentedGroup_three_gen_top (R : Set (FreeGroup (Fin 3))) :
    Subgroup.closure
      ({PresentedGroup.of (rels := R) 0, PresentedGroup.of 1, PresentedGroup.of 2} :
        Set (PresentedGroup R)) = ⊤ := by
  have hr : Set.range (PresentedGroup.of : Fin 3 → PresentedGroup R) =
      {PresentedGroup.of 0, PresentedGroup.of 1, PresentedGroup.of 2} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by rw [← hi]; fin_cases i <;> simp, fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rw [← hr, PresentedGroup.closure_range_of]

private lemma presentedGroup_two_gen_top (R : Set (FreeGroup (Fin 2))) :
    Subgroup.closure
      ({PresentedGroup.of (rels := R) 0, PresentedGroup.of 1} : Set (PresentedGroup R)) = ⊤ := by
  have hr : Set.range (PresentedGroup.of : Fin 2 → PresentedGroup R) =
      {PresentedGroup.of 0, PresentedGroup.of 1} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by rw [← hi]; fin_cases i <;> simp, fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rw [← hr, PresentedGroup.closure_range_of]

private lemma gpRot_mul_gpSwap_of_sq_one {n k : ℕ} (h1 : (k : ZMod n) ^ 2 = 1) :
    gpRot n k * gpSwap n k (Or.inl h1) = gpSwap n k (Or.inl h1) * (gpRot n k) ^ k := by
  rw [gpRot_pow]
  ext (j | j)
  · simp only [RelIso.mul_apply, gpSwap_apply_inl, gpRot_apply_inr, gpShift_apply_inl,
      Sum.inr.injEq]
    calc (k : ZMod n) * j + 1 = (k : ZMod n) * j + (k : ZMod n) ^ 2 := by rw [h1]
      _ = (k : ZMod n) * (j + (k : ZMod n)) := by ring
  · simp only [RelIso.mul_apply, gpSwap_apply_inr, gpRot_apply_inl, gpShift_apply_inr,
      Sum.inl.injEq]
    calc (k : ZMod n) * j + 1 = (k : ZMod n) * j + (k : ZMod n) ^ 2 := by rw [h1]
      _ = (k : ZMod n) * (j + (k : ZMod n)) := by ring

private lemma gpRot_mul_gpSwap_symm_of_sq_neg_one {n k : ℕ} (hneg1 : (k : ZMod n) ^ 2 = -1) :
    gpRot n k * (gpSwap n k (Or.inr hneg1)).symm =
      (gpSwap n k (Or.inr hneg1)).symm * (gpRot n k) ^ k := by
  rw [gpSwap_symm_of_sq_neg_one _ hneg1, gpRot_pow]
  ext (j | j)
  · simp only [RelIso.mul_apply, gpSwap_apply_inl, gpReflect_apply_inr, gpRot_apply_inr,
      gpShift_apply_inl, Sum.inr.injEq]
    calc -((k : ZMod n) * j) + 1 = -((k : ZMod n) * j) - (k : ZMod n) ^ 2 := by
          rw [hneg1]; ring
      _ = -((k : ZMod n) * (j + (k : ZMod n))) := by ring
  · simp only [RelIso.mul_apply, gpSwap_apply_inr, gpReflect_apply_inl, gpRot_apply_inl,
      gpShift_apply_inr, Sum.inl.injEq]
    calc -((k : ZMod n) * j) + 1 = -((k : ZMod n) * j) - (k : ZMod n) ^ 2 := by
          rw [hneg1]; ring
      _ = -((k : ZMod n) * (j + (k : ZMod n))) := by ring

private lemma gpAutRelatorsOne_satisfied (n k : ℕ) (h1 : (k : ZMod n) ^ 2 = 1) :
    ∀ r ∈ gpAutRelatorsOne n k,
      FreeGroup.lift ![gpRot n k, gpReflect n k, gpSwap n k (Or.inl h1)] r = 1 := by
  intro r hr
  rw [gpAutRelatorsOne_def] at hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [map_pow, gpRot_pow_n]
  · simp [map_pow, gpReflect_sq]
  · simp [map_pow, gpSwap_sq_of_sq_one _ h1]
  · simp [map_mul, map_inv, gpRot_mul_gpReflect, mul_inv_cancel]
  · simp [map_mul, map_inv, map_pow, gpRot_mul_gpSwap_of_sq_one h1]
  · simp [map_mul, map_inv, gpReflect_mul_gpSwap]

private lemma gpAutRelatorsNegOneRepaired_satisfied (n k : ℕ) (hneg1 : (k : ZMod n) ^ 2 = -1) :
    ∀ r ∈ gpAutRelatorsNegOneRepaired n k,
      FreeGroup.lift ![gpRot n k, gpReflect n k, (gpSwap n k (Or.inr hneg1)).symm] r = 1 := by
  intro r hr
  rw [gpAutRelatorsNegOneRepaired_def] at hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  let γ := gpSwap n k (Or.inr hneg1)
  have hγ_symm : γ.symm = gpReflect n k * γ := gpSwap_symm_of_sq_neg_one (Or.inr hneg1) hneg1
  have hγ2 : γ.symm ^ 2 = gpReflect n k := by
    rw [hγ_symm, sq]
    calc (gpReflect n k * γ) * (gpReflect n k * γ)
        = gpReflect n k * (γ * gpReflect n k) * γ := by simp only [mul_assoc]
      _ = gpReflect n k * (gpReflect n k * γ) * γ := by
          rw [gpSwap_mul_gpReflect n k (Or.inr hneg1)]
      _ = (gpReflect n k) ^ 2 * γ ^ 2 := by rw [sq, sq]; simp only [mul_assoc]
      _ = gpReflect n k := by
          rw [gpReflect_sq, one_mul, gpSwap_sq_of_sq_neg_one (Or.inr hneg1) hneg1]
  have hβγ : gpReflect n k * γ.symm = γ.symm * gpReflect n k := by
    calc gpReflect n k * γ.symm
        = gpReflect n k * (gpReflect n k * γ) := by rw [hγ_symm]
      _ = gpReflect n k * (γ * gpReflect n k) := by rw [gpReflect_mul_gpSwap n k (Or.inr hneg1)]
      _ = (gpReflect n k * γ) * gpReflect n k := (mul_assoc _ _ _).symm
      _ = γ.symm * gpReflect n k := by rw [← hγ_symm]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [map_pow, gpRot_pow_n]
  · simp [map_pow, gpReflect_sq]
  · simp [map_mul, map_pow, map_inv, show (gpSwap n k (Or.inr hneg1)).symm = γ.symm from rfl, hγ2]
  · simp [map_mul, map_inv, gpRot_mul_gpReflect, mul_inv_cancel]
  · simp [map_mul, map_inv, map_pow, gpRot_mul_gpSwap_symm_of_sq_neg_one hneg1]
  · simp [map_mul, map_inv, show (gpSwap n k (Or.inr hneg1)).symm = γ.symm from rfl, hβγ]

private lemma gpAutRelatorsDihedral_satisfied (n k : ℕ) :
    ∀ r ∈ gpAutRelatorsDihedral n,
      FreeGroup.lift ![gpRot n k, gpReflect n k] r = 1 := by
  intro r hr
  rw [gpAutRelatorsDihedral_def] at hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · simp [map_pow, gpRot_pow_n]
  · simp [map_pow, gpReflect_sq]
  · simp [map_mul, map_inv, gpRot_mul_gpReflect, mul_inv_cancel]

private noncomputable def mulEquivOfSurjAndCard {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hsurj : Function.Surjective φ) (hfinG : Finite G) {N : ℕ} (hN : 0 < N)
    (hcardG : Nat.card G ≤ N) (hcardH : Nat.card H = N) : G ≃* H := by
  have hfinH : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype G := Fintype.ofFinite G
  let : Fintype H := Fintype.ofFinite H
  have hle : Fintype.card H ≤ Fintype.card G := Fintype.card_le_of_surjective φ hsurj
  have hcard_eq : Fintype.card G = Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
    omega
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard_eq⟩)

/-- Group presentation for `Aut(GP(n, k))` when `k ^ 2 ≡ 1 (mod n)` ((a),
`main.tex:202`). -/
noncomputable def aut_gp_presentation_of_sq_one {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) (h1 : (k : ZMod n) ^ 2 = 1) :
    PresentedGroup (gpAutRelatorsOne n k) ≃*
      (generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k) := by
  let φ := PresentedGroup.toGroup (gpAutRelatorsOne_satisfied n k h1)
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff,
      ← gp_aut_closure_eq_top_of_sq_eq hk hnk hns (Or.inl h1), Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨PresentedGroup.of 0, by simp [φ]⟩
    · exact ⟨PresentedGroup.of 1, by simp [φ]⟩
    · exact ⟨PresentedGroup.of 2, by simp [φ]⟩
  have hcard := card_le_four_mul_of_gens (n := n) (k := k) (by omega)
    (a := PresentedGroup.of (rels := gpAutRelatorsOne n k) 0)
    (b := PresentedGroup.of (rels := gpAutRelatorsOne n k) 1)
    (c := PresentedGroup.of (rels := gpAutRelatorsOne n k) 2)
    (by change PresentedGroup.mk _ (FreeGroup.of 0 ^ n) = 1
        exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsOne_def]))
    (by change PresentedGroup.mk _ (FreeGroup.of 1 ^ 2) = 1
        exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsOne_def]))
    (Or.inl (by
      change PresentedGroup.mk _ (FreeGroup.of 2 ^ 2) = 1
      exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsOne_def])))
    (eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [gpAutRelatorsOne_def])))
    (eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [gpAutRelatorsOne_def])))
    (eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [gpAutRelatorsOne_def])))
    (presentedGroup_three_gen_top _)
  exact mulEquivOfSurjAndCard φ hsurj hcard.1 (by omega) hcard.2
    (card_gpAut_of_sq_eq hk hnk hns (Or.inl h1))

@[simp]
theorem aut_gp_presentation_of_sq_one_apply_of {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) (h1 : (k : ZMod n) ^ 2 = 1) (i : Fin 3) :
    aut_gp_presentation_of_sq_one hk hnk hns h1 (PresentedGroup.of i) =
      ![gpRot n k, gpReflect n k, gpSwap n k (Or.inl h1)] i := by
  dsimp [aut_gp_presentation_of_sq_one, mulEquivOfSurjAndCard]
  simp

/-- Evaluation of `aut_gp_presentation_of_sq_one` on `PresentedGroup.mk _ w`. -/
theorem aut_gp_presentation_of_sq_one_apply_mk {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) (h1 : (k : ZMod n) ^ 2 = 1)
    (w : FreeGroup (Fin 3)) :
    aut_gp_presentation_of_sq_one hk hnk hns h1 (PresentedGroup.mk _ w) =
      FreeGroup.lift ![gpRot n k, gpReflect n k, gpSwap n k (Or.inl h1)] w := by
  dsimp [aut_gp_presentation_of_sq_one, mulEquivOfSurjAndCard]
  rfl

/-- Repaired group presentation for `Aut(GP(n, k))` when `k ^ 2 ≡ -1 (mod n)` ((b),
`main.tex:204`, with `γ ^ 2 = β` realized by `γ = (gpSwap n k _).symm`). -/
noncomputable def aut_gp_presentation_of_sq_neg_one {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) (hneg1 : (k : ZMod n) ^ 2 = -1) :
    PresentedGroup (gpAutRelatorsNegOneRepaired n k) ≃*
      (generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k) := by
  let φ := PresentedGroup.toGroup (gpAutRelatorsNegOneRepaired_satisfied n k hneg1)
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff,
      ← gp_aut_closure_eq_top_of_sq_eq hk hnk hns (Or.inr hneg1), Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨PresentedGroup.of 0, by simp [φ]⟩
    · exact ⟨PresentedGroup.of 1, by simp [φ]⟩
    · refine ⟨(PresentedGroup.of 2)⁻¹, ?_⟩
      rw [map_inv, PresentedGroup.toGroup.of]
      rfl
  have hc2 : (PresentedGroup.of (rels := gpAutRelatorsNegOneRepaired n k) 2) ^ 2 =
      PresentedGroup.of 1 :=
    eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [gpAutRelatorsNegOneRepaired_def]))
  have hcard := card_le_four_mul_of_gens (n := n) (k := k) (by omega)
    (a := PresentedGroup.of (rels := gpAutRelatorsNegOneRepaired n k) 0)
    (b := PresentedGroup.of (rels := gpAutRelatorsNegOneRepaired n k) 1)
    (c := PresentedGroup.of (rels := gpAutRelatorsNegOneRepaired n k) 2)
    (by change PresentedGroup.mk _ (FreeGroup.of 0 ^ n) = 1
        exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsNegOneRepaired_def]))
    (by change PresentedGroup.mk _ (FreeGroup.of 1 ^ 2) = 1
        exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsNegOneRepaired_def]))
    (Or.inr hc2)
    (eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [gpAutRelatorsNegOneRepaired_def])))
    (eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [gpAutRelatorsNegOneRepaired_def])))
    (eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [gpAutRelatorsNegOneRepaired_def])))
    (presentedGroup_three_gen_top _)
  exact mulEquivOfSurjAndCard φ hsurj hcard.1 (by omega) hcard.2
    (card_gpAut_of_sq_eq hk hnk hns (Or.inr hneg1))

@[simp]
theorem aut_gp_presentation_of_sq_neg_one_apply_of {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) (hneg1 : (k : ZMod n) ^ 2 = -1) (i : Fin 3) :
    aut_gp_presentation_of_sq_neg_one hk hnk hns hneg1 (PresentedGroup.of i) =
      ![gpRot n k, gpReflect n k, (gpSwap n k (Or.inr hneg1)).symm] i := by
  dsimp [aut_gp_presentation_of_sq_neg_one, mulEquivOfSurjAndCard]
  simp

/-- Evaluation of `aut_gp_presentation_of_sq_neg_one` on `PresentedGroup.mk _ w`. -/
theorem aut_gp_presentation_of_sq_neg_one_apply_mk {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) (hneg1 : (k : ZMod n) ^ 2 = -1)
    (w : FreeGroup (Fin 3)) :
    aut_gp_presentation_of_sq_neg_one hk hnk hns hneg1 (PresentedGroup.mk _ w) =
      FreeGroup.lift ![gpRot n k, gpReflect n k, (gpSwap n k (Or.inr hneg1)).symm] w := by
  dsimp [aut_gp_presentation_of_sq_neg_one, mulEquivOfSurjAndCard]
  rfl

/-- Group presentation for `Aut(GP(n, k))` when `k ^ 2 ≢ ±1 (mod n)` ((c),
`main.tex:206`). -/
noncomputable def aut_gp_presentation_of_sq_ne {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) (h1 : (k : ZMod n) ^ 2 ≠ 1)
    (h2 : (k : ZMod n) ^ 2 ≠ -1) :
    PresentedGroup (gpAutRelatorsDihedral n) ≃*
      (generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k) := by
  let φ := PresentedGroup.toGroup (gpAutRelatorsDihedral_satisfied n k)
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff,
      ← gp_aut_eq_dihedralSubgroup_of_sq_ne hk hnk hns h1 h2, gpDihedralSubgroup_def,
      Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨PresentedGroup.of 0, by simp [φ]⟩
    · exact ⟨PresentedGroup.of 1, by simp [φ]⟩
  have hcard := card_le_two_mul_of_gens (n := n) (by omega)
    (a := PresentedGroup.of (rels := gpAutRelatorsDihedral n) 0)
    (b := PresentedGroup.of (rels := gpAutRelatorsDihedral n) 1)
    (by change PresentedGroup.mk _ (FreeGroup.of 0 ^ n) = 1
        exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsDihedral_def]))
    (by change PresentedGroup.mk _ (FreeGroup.of 1 ^ 2) = 1
        exact PresentedGroup.one_of_mem (by simp [gpAutRelatorsDihedral_def]))
    (eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [gpAutRelatorsDihedral_def])))
    (presentedGroup_two_gen_top _)
  exact mulEquivOfSurjAndCard φ hsurj hcard.1 (by omega) hcard.2
    (card_gpAut_of_sq_ne hk hnk hns h1 h2)

@[simp]
theorem aut_gp_presentation_of_sq_ne_apply_of {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) (h1 : (k : ZMod n) ^ 2 ≠ 1)
    (h2 : (k : ZMod n) ^ 2 ≠ -1) (i : Fin 2) :
    aut_gp_presentation_of_sq_ne hk hnk hns h1 h2 (PresentedGroup.of i) =
      ![gpRot n k, gpReflect n k] i := by
  dsimp [aut_gp_presentation_of_sq_ne, mulEquivOfSurjAndCard]
  simp

/-- Evaluation of `aut_gp_presentation_of_sq_ne` on `PresentedGroup.mk _ w`. -/
theorem aut_gp_presentation_of_sq_ne_apply_mk {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) (h1 : (k : ZMod n) ^ 2 ≠ 1)
    (h2 : (k : ZMod n) ^ 2 ≠ -1) (w : FreeGroup (Fin 2)) :
    aut_gp_presentation_of_sq_ne hk hnk hns h1 h2 (PresentedGroup.mk _ w) =
      FreeGroup.lift ![gpRot n k, gpReflect n k] w := by
  dsimp [aut_gp_presentation_of_sq_ne, mulEquivOfSurjAndCard]
  rfl

end GeneralizedPetersenAut

/-! ### 3. Automorphism Group Action on Switching Classes (Section 2.1) -/

section ActionOnSwitchingClasses

/-- Zaslavsky's automorphism group intersection identities (`main.tex:217`):
`Aut(sg) = Aut(Γ) ⊓ Aut(sg⁺) = Aut(Γ) ⊓ Aut(sg⁻) = Aut(sg⁺) ⊓ Aut(sg⁻)`. -/
theorem aut_signed_eq_inter {V : Type*} {Γ : SimpleGraph V} (sg : Γ.SignedOn) :
    sg.autPermSubgroup = Γ.permAutSubgroup ⊓ sg.posGraph.permAutSubgroup ∧
      Γ.permAutSubgroup ⊓ sg.posGraph.permAutSubgroup =
        Γ.permAutSubgroup ⊓ sg.negGraph.permAutSubgroup ∧
      Γ.permAutSubgroup ⊓ sg.negGraph.permAutSubgroup =
        sg.posGraph.permAutSubgroup ⊓ sg.negGraph.permAutSubgroup :=
  ⟨sg.autPermSubgroup_eq_inf_posGraph,
   sg.inf_posGraph_autPermSubgroup_eq_inf_negGraph,
   sg.inf_negGraph_autPermSubgroup_eq_posGraph_inf_negGraph⟩

/-- Equivariance of switching under graph automorphisms (, `main.tex:222-235`):
`(φ • sg₁).switch (θ ∘ φ.symm) = φ • (sg₁.switch θ)`. -/
theorem switch_smul_comp_symm {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ)
    (sg₁ : Γ.SignedOn) (θ : V → ℤˣ) :
    (φ • sg₁).switch (θ ∘ φ.symm) = φ • (sg₁.switch θ) :=
  SignedOn.switch_smul_comp_symm φ sg₁ θ

/-- Direct corollary of `switch_smul_comp_symm` (, `main.tex:222-235`):
if `sg₂ = sg₁.switch θ`, then `(φ • sg₁).switch (θ ∘ φ.symm) = φ • sg₂`. -/
theorem switch_smul_eq_of_isSwitchingEquiv {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ)
    {sg₁ sg₂ : Γ.SignedOn} {θ : V → ℤˣ} (h : sg₂ = sg₁.switch θ) :
    (φ • sg₁).switch (θ ∘ φ.symm) = φ • sg₂ := by
  subst h
  exact SignedOn.switch_smul_comp_symm φ sg₁ θ

/-- Orbit characterization of switching isomorphism (, `main.tex:237-249`):
`sg₁` and `sg₂` are switching isomorphic iff `⟦sg₁⟧` and `⟦sg₂⟧` lie in the same
`(Γ ≃g Γ)`-orbit on `Ω_s(Γ)`. -/
theorem switchingIso_iff_orbitRel {V : Type*} {Γ : SimpleGraph V} (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsSwitchingIso sg₂ ↔
      MulAction.orbitRel (Γ ≃g Γ) Γ.SwitchingClass ⟦sg₁⟧ ⟦sg₂⟧ :=
  SimpleGraph.isSwitchingIso_iff_orbitRel sg₁ sg₂

/-- Orbit-counting characterization (, `main.tex:237-249`): the number of
switching non-isomorphic signed graphs on `Γ` equals the number of `(Γ ≃g Γ)`-orbits on
`Ω_s(Γ)`. -/
theorem switchingIsoCount_eq_card_orbits {V : Type*} (Γ : SimpleGraph V) :
    switchingIsoCount Γ =
      Nat.card (Quotient (MulAction.orbitRel (Γ ≃g Γ) Γ.SwitchingClass)) :=
  SimpleGraph.switchingIsoCount_eq_card_orbitQuotient Γ

/-- Negative-subgraph isomorphism (, `main.tex:251-255`):
`(φ • sg).negGraph` is isomorphic to `sg.negGraph`. -/
def negGraph_smul_iso {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ) (sg : Γ.SignedOn) :
    (φ • sg).negGraph ≃g sg.negGraph :=
  SignedOn.negGraphSmulIso φ sg

/-- Definitional unfolding of `negGraph_smul_iso`. -/
theorem negGraph_smul_iso_def {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ)
    (sg : Γ.SignedOn) :
    negGraph_smul_iso φ sg = SignedOn.negGraphSmulIso φ sg := by rfl

@[simp]
theorem negGraph_smul_iso_apply {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ)
    (sg : Γ.SignedOn) (v : V) :
    negGraph_smul_iso φ sg v = φ.symm v := by rfl

/-- Existential form of `negGraph_smul_iso` (, `main.tex:251-255`). -/
theorem nonempty_negGraph_smul_iso {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ)
    (sg : Γ.SignedOn) :
    Nonempty ((φ • sg).negGraph ≃g sg.negGraph) :=
  SignedOn.nonempty_negGraph_smul_iso φ sg

end ActionOnSwitchingClasses

end Papers.arxiv_1909_06819
