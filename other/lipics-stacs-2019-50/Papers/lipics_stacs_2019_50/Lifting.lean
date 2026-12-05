module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Loff and Sagnik Mukhopadhyay, "Lifting
   Theorems for Equality", lipics-stacs-2019-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_50.Defs
public import Papers.lipics_stacs_2019_50.Thickness
public import Papers.lipics_stacs_2019_50.Projection
public import Papers.lipics_stacs_2019_50.QueryMeasures
public import Papers.lipics_stacs_2019_50.FourierRank
import CslibFrontier.Computability.Communication.Rectangle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equality Lifting Theorems and Applications

Formalization of Sections 2, 3, and 4 of `lipics-stacs-2019-50` ("Lifting Theorems for Equality"):
* Parameter bounds for `n ≥ 40 · log₂ p` (hence `n ≥ 100 · log₂ p`), `τ = 2^{-n/4}`, `φ = 2^{-n/8}`,
* Protocol simulation via Lemma 28 (Projection Lemma), Lemma 23, and Lemma 30,
* **Theorem 13**: `n · D_0^{dt}(f) ≤ 20 · D^{cc}(f ∘ Eq_n)` for `n ≥ 100 · log₂ p` (and exact
  constant-`1` bound for `p ≤ 1`),
* **Theorem 8**: `n · (log₂ L^{dt}(f) / log₂ p) ≤ 40 · D^{cc}(f ∘ Eq_n)`,
* **Corollary 15**: lifting for AND-decision-tree complexity `D_{AND}^{dt}`,
* **Corollary 16**: lifting for the disjointness gadget `Disj_n`,
* **Corollary 17**: lifting from parity decision trees for `f ∘ NOR_n` plus the `n`-query upper
  bound for `counterexampleRel p ∘ NOR_n`,
* **Corollary 18**: tight `Θ(p · n)` communication complexity of Bob's tea-break puzzle,
* Joint non-vacuity and edge-case witnesses.
-/

public section

namespace Papers.lipics_stacs_2019_50

open Finset Cslib Cslib.Communication Cslib.BitString

/-! ### Parameter inequalities for the lifting simulation -/

private theorem forty_le_of_log_bound {p n : ℕ} (hp : 2 ≤ p)
    (hn : 40 * Real.logb 2 (p : ℝ) ≤ (n : ℝ)) : 40 ≤ n := by
  have hlog : (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (p : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp)
  have hnR : (40 : ℝ) ≤ (n : ℝ) := by linarith
  exact_mod_cast hnR

private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem one_add_half_le_two_rpow {x : ℝ} (hx : 0 ≤ x) :
    1 + x / 2 ≤ (2 : ℝ) ^ x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : x / 2 ≤ Real.log 2 * x := by
    have := mul_le_mul_of_nonneg_right one_half_le_log_two hx
    linarith
  have h2 : Real.log 2 * x + 1 ≤ Real.exp (Real.log 2 * x) := Real.add_one_le_exp _
  linarith

private theorem tau_le_phi_div_eight_p {p n : ℕ} (hp : 2 ≤ p)
    (hn : 40 * Real.logb 2 (p : ℝ) ≤ (n : ℝ)) :
    (2 : ℝ) ^ (-(n : ℝ) / 4) ≤ (2 : ℝ) ^ (-(n : ℝ) / 8) / (8 * (p : ℝ)) := by
  have hn40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast forty_le_of_log_bound hp hn
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  rw [le_div_iff₀ (by positivity)]
  have hp_eq : (p : ℝ) = (2 : ℝ) ^ (Real.logb 2 (p : ℝ)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hp_pos).symm
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  have hlhs : (2 : ℝ) ^ (-(n : ℝ) / 4) * (8 * (p : ℝ)) =
      (2 : ℝ) ^ (-(n : ℝ) / 4 + 3 + Real.logb 2 (p : ℝ)) := by
    calc (2 : ℝ) ^ (-(n : ℝ) / 4) * (8 * (p : ℝ))
        = (2 : ℝ) ^ (-(n : ℝ) / 4) * (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (Real.logb 2 (p : ℝ)) := by
          conv_lhs => rw [h8, hp_eq]
          ring
      _ = (2 : ℝ) ^ (-(n : ℝ) / 4 + 3) * (2 : ℝ) ^ (Real.logb 2 (p : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ (-(n : ℝ) / 4 + 3 + Real.logb 2 (p : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
  rw [hlhs]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

private theorem p_le_one_twelfth_two_rpow {p n : ℕ} (hp : 2 ≤ p)
    (hn : 40 * Real.logb 2 (p : ℝ) ≤ (n : ℝ)) :
    (p : ℝ) ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ (-(n : ℝ) / 4) * (2 : ℝ) ^ n) := by
  have hn40 : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast forty_le_of_log_bound hp hn
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hexp_eq : (2 : ℝ) ^ (-(n : ℝ) / 4) * (2 : ℝ) ^ n = (2 : ℝ) ^ (3 * (n : ℝ) / 4) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [hexp_eq]
  have hlog_le : 4 + Real.logb 2 (p : ℝ) ≤ (2 : ℝ) ^ (3 * (n : ℝ) / 4) := by
    have h1 := one_add_half_le_two_rpow (x := 3 * (n : ℝ) / 4) (by linarith)
    linarith
  have h16p : (16 : ℝ) * (p : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (3 * (n : ℝ) / 4)) := by
    have hp_eq : (p : ℝ) = (2 : ℝ) ^ (Real.logb 2 (p : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hp_pos).symm
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16, hp_eq, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
  linarith

private theorem two_rpow_div_ten_le_inv_two_phi {n : ℕ} (hn40 : 40 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) / 10) ≤ 1 / (2 * (2 : ℝ) ^ (-(n : ℝ) / 8)) := by
  have hnR : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
  have hrhs : 1 / (2 * (2 : ℝ) ^ (-(n : ℝ) / 8)) = (2 : ℝ) ^ ((n : ℝ) / 8 - 1) := by
    rw [one_div, show (2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 8) = (2 : ℝ) ^ (1 + (-(n : ℝ) / 8)) by
      rw [Real.rpow_add (by norm_num), Real.rpow_one], ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  rw [hrhs]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

/-! ### Protocol simulation (Section 4.1) -/

private theorem isAvgThick_subset_large {n p : ℕ} {I F : Finset (Fin p)}
    {S S₁ : Finset (↥I → BitString n)} {φ c : ℝ}
    (hsub : S₁ ⊆ S) (hc : 0 ≤ c) (hφ : 0 ≤ φ)
    (havg : IsAvgThick S F φ) (hcard : c * (S.card : ℝ) ≤ (S₁.card : ℝ)) :
    IsAvgThick S₁ F (c * φ) := by
  rw [isAvgThick_iff] at havg ⊢
  intro i hi
  have hproj_le : ((projErase S₁ i).card : ℝ) ≤ ((projErase S i).card : ℝ) := by
    have hproj_sub : projErase S₁ i ⊆ projErase S i := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := (mem_projErase_iff S₁ i t).mp ht
      exact (mem_projErase_iff S i _).mpr ⟨s, hsub hs, rfl⟩
    exact_mod_cast Finset.card_le_card hproj_sub
  calc (c * φ) * (2 : ℝ) ^ n * ((projErase S₁ i).card : ℝ)
      = c * (φ * (2 : ℝ) ^ n * ((projErase S₁ i).card : ℝ)) := by ring
    _ ≤ c * (φ * (2 : ℝ) ^ n * ((projErase S i).card : ℝ)) := by gcongr
    _ ≤ c * (S.card : ℝ) := by gcongr; exact havg i hi
    _ ≤ (S₁.card : ℝ) := hcard

/-- Given a nonempty `(φ / 2)`-average-thick square `Sq'` and a Boolean partition `bit` on `Sq'.S`,
there exists a bit value `c` and a nonempty subset `S'' ⊆ Sq'.S` monochromatic for `bit` such
that `Sq'.restrictSub hS''` is `τ`-thick on `F'` with density at least `(1 / 4) · Density(Sq')`. -/
private theorem stepThickSubsquare {n p : ℕ} (Sq' : Square n p) (F' : Finset (Fin p))
    (hp : 0 < p) {τ φ : ℝ} (hφ : 0 < φ) (hτ_le : τ ≤ φ / (8 * (p : ℝ)))
    (hS' : Sq'.S.Nonempty) (havg : Sq'.IsAvgThick F' (φ / 2))
    (bit : (↥Sq'.I → BitString n) → Bool) :
    ∃ (c : Bool) (S'' : Finset (↥Sq'.I → BitString n)) (hS'' : S'' ⊆ Sq'.S),
      S''.Nonempty ∧ (Sq'.restrictSub hS'').IsThick F' τ ∧
      (1 / 4 : ℝ) * Sq'.density ≤ (Sq'.restrictSub hS'').density ∧
      (∀ s ∈ S'', bit s = c) := by
  let S₀ := Sq'.S.filter fun s => bit s = false
  let S₁ := Sq'.S.filter fun s => bit s = true
  have hsum : S₀.card + S₁.card = Sq'.S.card := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro s hs₀ hs₁
      exact Bool.noConfusion ((Finset.mem_filter.mp hs₀).2.symm.trans (Finset.mem_filter.mp hs₁).2)
    have hunion : S₀ ∪ S₁ = Sq'.S := by
      ext s
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      cases bit s <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hmaj : ∃ c : Bool,
      (1 / 2 : ℝ) * (Sq'.S.card : ℝ) ≤ ((Sq'.S.filter fun s => bit s = c).card : ℝ) := by
    have hsumR : (S₀.card : ℝ) + (S₁.card : ℝ) = (Sq'.S.card : ℝ) := by exact_mod_cast hsum
    by_cases hle : (S₀.card : ℝ) ≤ (S₁.card : ℝ)
    · exact ⟨true, by dsimp only [S₁] at hle hsumR; linarith⟩
    · exact ⟨false, by dsimp only [S₀] at hle hsumR; linarith⟩
  obtain ⟨c, hc_card⟩ := hmaj
  let Sc := Sq'.S.filter fun s => bit s = c
  have hSc_sub : Sc ⊆ Sq'.S := Finset.filter_subset _ _
  have hSc_avg : IsAvgThick Sc F' ((1 / 2 : ℝ) * (φ / 2)) :=
    isAvgThick_subset_large hSc_sub (by norm_num) (by positivity)
      ((Square.isAvgThick_iff Sq' F' (φ / 2)).mp havg) hc_card
  obtain ⟨S'', hS''_sub_Sc, hS''_thick, hS''_card⟩ :=
    lemma_23_exists_subset_isThick_of_isAvgThick hp (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hSc_avg
  have hS''_sub : S'' ⊆ Sq'.S := hS''_sub_Sc.trans hSc_sub
  have hparam : τ ≤ ((1 / 2 : ℝ) / (p : ℝ)) * ((1 / 2 : ℝ) * (φ / 2)) := by
    have hEq : ((1 / 2 : ℝ) / (p : ℝ)) * ((1 / 2 : ℝ) * (φ / 2)) = φ / (8 * (p : ℝ)) := by ring
    rwa [hEq]
  have hS''_thick' : IsThick S'' F' τ := hS''_thick.mono_param hparam
  have hcard_quarter : (1 / 4 : ℝ) * (Sq'.S.card : ℝ) ≤ (S''.card : ℝ) := by
    calc (1 / 4 : ℝ) * (Sq'.S.card : ℝ)
        = (1 - 1 / 2 : ℝ) * ((1 / 2 : ℝ) * (Sq'.S.card : ℝ)) := by ring
      _ ≤ (1 - 1 / 2 : ℝ) * (Sc.card : ℝ) := by gcongr
      _ ≤ (S''.card : ℝ) := hS''_card
  have hS''_ne : S''.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hpos : (0 : ℝ) < (Sq'.S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS'
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hcard_quarter
    linarith
  refine ⟨c, S'', hS''_sub, hS''_ne, Square.restrictSub_isThick Sq' hS''_sub hS''_thick', ?_, ?_⟩
  · rw [Square.restrictSub_density, Square.density_eq]
    calc (1 / 4 : ℝ) * ((Sq'.S.card : ℝ) / (2 : ℝ) ^ (n * Sq'.I.card))
        = ((1 / 4 : ℝ) * (Sq'.S.card : ℝ)) / (2 : ℝ) ^ (n * Sq'.I.card) := by ring
      _ ≤ (S''.card : ℝ) / (2 : ℝ) ^ (n * Sq'.I.card) := by gcongr
  · intro s hs
    exact (Finset.mem_filter.mp (hS''_sub_Sc hs)).2

/-- Core protocol simulation (Section 4.1): any deterministic communication protocol `π` on
`(Fin p → BitString n) × (Fin p → BitString n)` can be simulated on any nonempty `τ`-thick square
`Sq` by a decision tree `t` with `(1/4)^π.depth · (1/(2φ))^{zeroDepth t} · Density(Sq) ≤ 1`. -/
private theorem simulateProtocol {n p : ℕ} {C : Type*}
    (hp : 0 < p) {τ φ : ℝ} (hτ : 0 ≤ τ) (hφ : 0 < φ)
    (hτ_le : τ ≤ φ / (8 * (p : ℝ)))
    (hp_bound : (p : ℝ) ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (τ * (2 : ℝ) ^ n))
    (π : Protocol (Fin p → BitString n) (Fin p → BitString n) C)
    (Sq : Square n p) (F : Finset (Fin p)) (hFI : F ⊆ Sq.I)
    (hS : Sq.S.Nonempty) (hthick : Sq.IsThick F τ) :
    ∃ t : DecisionTree (Fin p) C,
      (∀ z : Fin p → Bool,
        (∀ i ∈ Sq.I \ F, z i = true) → (∀ i ∉ Sq.I, z i = false) →
        ∃ x ∈ Sq.A, ∃ y ∈ Sq.B,
          (∀ i : Fin p, eqGadget n (x i) (y i) = z i) ∧ π.run x y = t.eval z) ∧
      (1 / 4 : ℝ) ^ π.depth * (1 / (2 * φ)) ^ zeroDepth t * Sq.density ≤ 1 := by
  induction π generalizing Sq F with
  | output c =>
    refine ⟨DecisionTree.leaf c, ?_, ?_⟩
    · intro z hz1 hz0
      obtain ⟨x, hx, y, hy, heq⟩ :=
        lemma_30_exists_pair_eq Sq F hFI hS hτ hp_bound hthick z hz1 hz0
      exact ⟨x, hx, y, hy, heq, rfl⟩
    · simp only [Protocol.depth_output, zeroDepth_leaf, pow_zero, one_mul]
      exact Square.density_le_one Sq
  | alice send π₀ π₁ ih₀ ih₁ =>
    let P : (Fin p → Bool) → C → Prop := fun z out =>
      (∀ i ∈ Sq.I \ F, z i = true) → (∀ i ∉ Sq.I, z i = false) →
        ∃ x ∈ Sq.A, ∃ y ∈ Sq.B,
          (∀ i : Fin p, eqGadget n (x i) (y i) = z i) ∧
          (Protocol.alice send π₀ π₁).run x y = out
    refine lemma_28_projection_tree Sq F hFI hτ hφ hp_bound hthick P
      ((1 / 4 : ℝ) ^ (Protocol.alice send π₀ π₁).depth) (by positivity) ?_
    intro E E₀ Sq' hEF hE₀E hA' hB' hI' _hSq'_dens hSq'_avg hSq'_ne
    have hS' : Sq'.S.Nonempty := hSq'_ne hS
    obtain ⟨c, S'', hS''_sub, hS''_ne, hthick'', hdens'', hbit⟩ :=
      stepThickSubsquare Sq' (F \ E) hp hφ hτ_le hS' hSq'_avg
        (fun s => send (joinCompl s (Sq'.α s)))
    let Sq'' := Sq'.restrictSub hS''_sub
    have hI'' : Sq''.I = Sq'.I := Square.restrictSub_I Sq' hS''_sub
    have hA'' : Sq''.A ⊆ Sq'.A := Square.restrictSub_A_subset Sq' hS''_sub
    have hB'' : Sq''.B ⊆ Sq'.B := Square.restrictSub_B_subset Sq' hS''_sub
    have hS'' : Sq''.S.Nonempty := Square.restrictSub_nonempty Sq' hS''_sub hS''_ne
    have hF'I'' : F \ E ⊆ Sq''.I := by
      intro i hi
      rw [hI'', hI']
      exact Finset.mem_sdiff.mpr
        ⟨hFI (Finset.mem_sdiff.mp hi).1, fun hi0 => (Finset.mem_sdiff.mp hi).2 (hE₀E hi0)⟩
    have hsend_eq : ∀ x ∈ Sq''.A, send x = c := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := (Square.mem_restrictSub_A_iff Sq' hS''_sub x).mp hx
      exact hbit s hs
    have hconsistent : ∀ z : Fin p → Bool,
        (∀ i ∈ E \ E₀, z i = true) → (∀ i ∈ E₀, z i = false) →
        (∀ i ∈ Sq.I \ F, z i = true) → (∀ i ∉ Sq.I, z i = false) →
        (∀ i ∈ Sq''.I \ (F \ E), z i = true) ∧ (∀ i ∉ Sq''.I, z i = false) := by
      intro z hzE1 hzE0 hz1 hz0
      constructor
      · intro i hi
        rw [hI'', hI'] at hi
        have hiI : i ∈ Sq.I := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
        have hiNotE₀ : i ∉ E₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
        have hiNotFE : i ∉ F \ E := (Finset.mem_sdiff.mp hi).2
        by_cases hiF : i ∈ F
        · have hiE : i ∈ E := by
            by_contra hnot
            exact hiNotFE (Finset.mem_sdiff.mpr ⟨hiF, hnot⟩)
          exact hzE1 i (Finset.mem_sdiff.mpr ⟨hiE, hiNotE₀⟩)
        · exact hz1 i (Finset.mem_sdiff.mpr ⟨hiI, hiF⟩)
      · intro i hi
        rw [hI'', hI'] at hi
        by_cases hiI : i ∈ Sq.I
        · have hiE₀ : i ∈ E₀ := by
            by_contra hnot
            exact hi (Finset.mem_sdiff.mpr ⟨hiI, hnot⟩)
          exact hzE0 i hiE₀
        · exact hz0 i hiI
    cases c with
    | false =>
      obtain ⟨t, ht_run, ht_bd⟩ := ih₀ Sq'' (F \ E) hF'I'' hS'' hthick''
      refine ⟨t, fun z hzE1 hzE0 hz1 hz0 => ?_, ?_⟩
      · obtain ⟨hz1'', hz0''⟩ := hconsistent z hzE1 hzE0 hz1 hz0
        obtain ⟨x, hx, y, hy, heq, hrun⟩ := ht_run z hz1'' hz0''
        refine ⟨x, hA' (hA'' hx), y, hB' (hB'' hy), heq, ?_⟩
        rw [Protocol.run_alice, hsend_eq x hx, Bool.cond_false, hrun]
      · have hdep : π₀.depth + 1 ≤ (Protocol.alice send π₀ π₁).depth := by
          simp only [Protocol.depth_alice]
          omega
        have hpow : (1 / 4 : ℝ) ^ (Protocol.alice send π₀ π₁).depth ≤
            (1 / 4 : ℝ) ^ (π₀.depth + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hdep
        calc (1 / 4 : ℝ) ^ (Protocol.alice send π₀ π₁).depth *
              (1 / (2 * φ)) ^ zeroDepth t * Sq'.density
            ≤ (1 / 4 : ℝ) ^ (π₀.depth + 1) * (1 / (2 * φ)) ^ zeroDepth t * Sq'.density := by
              have := Square.density_nonneg Sq'
              gcongr
          _ = (1 / 4 : ℝ) ^ π₀.depth * (1 / (2 * φ)) ^ zeroDepth t *
              ((1 / 4 : ℝ) * Sq'.density) := by rw [pow_succ]; ring
          _ ≤ (1 / 4 : ℝ) ^ π₀.depth * (1 / (2 * φ)) ^ zeroDepth t * Sq''.density := by gcongr
          _ ≤ 1 := ht_bd
    | true =>
      obtain ⟨t, ht_run, ht_bd⟩ := ih₁ Sq'' (F \ E) hF'I'' hS'' hthick''
      refine ⟨t, fun z hzE1 hzE0 hz1 hz0 => ?_, ?_⟩
      · obtain ⟨hz1'', hz0''⟩ := hconsistent z hzE1 hzE0 hz1 hz0
        obtain ⟨x, hx, y, hy, heq, hrun⟩ := ht_run z hz1'' hz0''
        refine ⟨x, hA' (hA'' hx), y, hB' (hB'' hy), heq, ?_⟩
        rw [Protocol.run_alice, hsend_eq x hx, Bool.cond_true, hrun]
      · have hdep : π₁.depth + 1 ≤ (Protocol.alice send π₀ π₁).depth := by
          simp only [Protocol.depth_alice]
          omega
        have hpow : (1 / 4 : ℝ) ^ (Protocol.alice send π₀ π₁).depth ≤
            (1 / 4 : ℝ) ^ (π₁.depth + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hdep
        calc (1 / 4 : ℝ) ^ (Protocol.alice send π₀ π₁).depth *
              (1 / (2 * φ)) ^ zeroDepth t * Sq'.density
            ≤ (1 / 4 : ℝ) ^ (π₁.depth + 1) * (1 / (2 * φ)) ^ zeroDepth t * Sq'.density := by
              have := Square.density_nonneg Sq'
              gcongr
          _ = (1 / 4 : ℝ) ^ π₁.depth * (1 / (2 * φ)) ^ zeroDepth t *
              ((1 / 4 : ℝ) * Sq'.density) := by rw [pow_succ]; ring
          _ ≤ (1 / 4 : ℝ) ^ π₁.depth * (1 / (2 * φ)) ^ zeroDepth t * Sq''.density := by gcongr
          _ ≤ 1 := ht_bd
  | bob send π₀ π₁ ih₀ ih₁ =>
    let P : (Fin p → Bool) → C → Prop := fun z out =>
      (∀ i ∈ Sq.I \ F, z i = true) → (∀ i ∉ Sq.I, z i = false) →
        ∃ x ∈ Sq.A, ∃ y ∈ Sq.B,
          (∀ i : Fin p, eqGadget n (x i) (y i) = z i) ∧
          (Protocol.bob send π₀ π₁).run x y = out
    refine lemma_28_projection_tree Sq F hFI hτ hφ hp_bound hthick P
      ((1 / 4 : ℝ) ^ (Protocol.bob send π₀ π₁).depth) (by positivity) ?_
    intro E E₀ Sq' hEF hE₀E hA' hB' hI' _hSq'_dens hSq'_avg hSq'_ne
    have hS' : Sq'.S.Nonempty := hSq'_ne hS
    obtain ⟨c, S'', hS''_sub, hS''_ne, hthick'', hdens'', hbit⟩ :=
      stepThickSubsquare Sq' (F \ E) hp hφ hτ_le hS' hSq'_avg
        (fun s => send (joinCompl s (Sq'.β s)))
    let Sq'' := Sq'.restrictSub hS''_sub
    have hI'' : Sq''.I = Sq'.I := Square.restrictSub_I Sq' hS''_sub
    have hA'' : Sq''.A ⊆ Sq'.A := Square.restrictSub_A_subset Sq' hS''_sub
    have hB'' : Sq''.B ⊆ Sq'.B := Square.restrictSub_B_subset Sq' hS''_sub
    have hS'' : Sq''.S.Nonempty := Square.restrictSub_nonempty Sq' hS''_sub hS''_ne
    have hF'I'' : F \ E ⊆ Sq''.I := by
      intro i hi
      rw [hI'', hI']
      exact Finset.mem_sdiff.mpr
        ⟨hFI (Finset.mem_sdiff.mp hi).1, fun hi0 => (Finset.mem_sdiff.mp hi).2 (hE₀E hi0)⟩
    have hsend_eq : ∀ y ∈ Sq''.B, send y = c := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := (Square.mem_restrictSub_B_iff Sq' hS''_sub y).mp hy
      exact hbit s hs
    have hconsistent : ∀ z : Fin p → Bool,
        (∀ i ∈ E \ E₀, z i = true) → (∀ i ∈ E₀, z i = false) →
        (∀ i ∈ Sq.I \ F, z i = true) → (∀ i ∉ Sq.I, z i = false) →
        (∀ i ∈ Sq''.I \ (F \ E), z i = true) ∧ (∀ i ∉ Sq''.I, z i = false) := by
      intro z hzE1 hzE0 hz1 hz0
      constructor
      · intro i hi
        rw [hI'', hI'] at hi
        have hiI : i ∈ Sq.I := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
        have hiNotE₀ : i ∉ E₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
        have hiNotFE : i ∉ F \ E := (Finset.mem_sdiff.mp hi).2
        by_cases hiF : i ∈ F
        · have hiE : i ∈ E := by
            by_contra hnot
            exact hiNotFE (Finset.mem_sdiff.mpr ⟨hiF, hnot⟩)
          exact hzE1 i (Finset.mem_sdiff.mpr ⟨hiE, hiNotE₀⟩)
        · exact hz1 i (Finset.mem_sdiff.mpr ⟨hiI, hiF⟩)
      · intro i hi
        rw [hI'', hI'] at hi
        by_cases hiI : i ∈ Sq.I
        · have hiE₀ : i ∈ E₀ := by
            by_contra hnot
            exact hi (Finset.mem_sdiff.mpr ⟨hiI, hnot⟩)
          exact hzE0 i hiE₀
        · exact hz0 i hiI
    cases c with
    | false =>
      obtain ⟨t, ht_run, ht_bd⟩ := ih₀ Sq'' (F \ E) hF'I'' hS'' hthick''
      refine ⟨t, fun z hzE1 hzE0 hz1 hz0 => ?_, ?_⟩
      · obtain ⟨hz1'', hz0''⟩ := hconsistent z hzE1 hzE0 hz1 hz0
        obtain ⟨x, hx, y, hy, heq, hrun⟩ := ht_run z hz1'' hz0''
        refine ⟨x, hA' (hA'' hx), y, hB' (hB'' hy), heq, ?_⟩
        rw [Protocol.run_bob, hsend_eq y hy, Bool.cond_false, hrun]
      · have hdep : π₀.depth + 1 ≤ (Protocol.bob send π₀ π₁).depth := by
          simp only [Protocol.depth_bob]
          omega
        have hpow : (1 / 4 : ℝ) ^ (Protocol.bob send π₀ π₁).depth ≤
            (1 / 4 : ℝ) ^ (π₀.depth + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hdep
        calc (1 / 4 : ℝ) ^ (Protocol.bob send π₀ π₁).depth *
              (1 / (2 * φ)) ^ zeroDepth t * Sq'.density
            ≤ (1 / 4 : ℝ) ^ (π₀.depth + 1) * (1 / (2 * φ)) ^ zeroDepth t * Sq'.density := by
              have := Square.density_nonneg Sq'
              gcongr
          _ = (1 / 4 : ℝ) ^ π₀.depth * (1 / (2 * φ)) ^ zeroDepth t *
              ((1 / 4 : ℝ) * Sq'.density) := by rw [pow_succ]; ring
          _ ≤ (1 / 4 : ℝ) ^ π₀.depth * (1 / (2 * φ)) ^ zeroDepth t * Sq''.density := by gcongr
          _ ≤ 1 := ht_bd
    | true =>
      obtain ⟨t, ht_run, ht_bd⟩ := ih₁ Sq'' (F \ E) hF'I'' hS'' hthick''
      refine ⟨t, fun z hzE1 hzE0 hz1 hz0 => ?_, ?_⟩
      · obtain ⟨hz1'', hz0''⟩ := hconsistent z hzE1 hzE0 hz1 hz0
        obtain ⟨x, hx, y, hy, heq, hrun⟩ := ht_run z hz1'' hz0''
        refine ⟨x, hA' (hA'' hx), y, hB' (hB'' hy), heq, ?_⟩
        rw [Protocol.run_bob, hsend_eq y hy, Bool.cond_true, hrun]
      · have hdep : π₁.depth + 1 ≤ (Protocol.bob send π₀ π₁).depth := by
          simp only [Protocol.depth_bob]
          omega
        have hpow : (1 / 4 : ℝ) ^ (Protocol.bob send π₀ π₁).depth ≤
            (1 / 4 : ℝ) ^ (π₁.depth + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hdep
        calc (1 / 4 : ℝ) ^ (Protocol.bob send π₀ π₁).depth *
              (1 / (2 * φ)) ^ zeroDepth t * Sq'.density
            ≤ (1 / 4 : ℝ) ^ (π₁.depth + 1) * (1 / (2 * φ)) ^ zeroDepth t * Sq'.density := by
              have := Square.density_nonneg Sq'
              gcongr
          _ = (1 / 4 : ℝ) ^ π₁.depth * (1 / (2 * φ)) ^ zeroDepth t *
              ((1 / 4 : ℝ) * Sq'.density) := by rw [pow_succ]; ring
          _ ≤ (1 / 4 : ℝ) ^ π₁.depth * (1 / (2 * φ)) ^ zeroDepth t * Sq''.density := by gcongr
          _ ≤ 1 := ht_bd

/-! ### Theorem 13: Lifting 0-query complexity to communication complexity of `f ∘ Eq_n` -/

/-- Strengthened parameter form of **Theorem 13**: for `p ≥ 2` and `n ≥ 40 · log₂ p`,
`n · D_0^{dt}(f) ≤ 20 · D^{cc}(f ∘ Eq_n)`. -/
theorem theorem_13_lifting_eD0_forty {p n : ℕ} {C : Type*} (f : BoolRel p C)
    (hp : 2 ≤ p) (hn : 40 * Real.logb 2 (p : ℝ) ≤ (n : ℝ)) :
    (n : ℕ∞) * eD0 f ≤ 20 * eDcc (composeGadget f (eqGadget n)) := by
  have hn40 : 40 ≤ n := forty_le_of_log_bound hp hn
  have hpos_p : 0 < p := by omega
  let τ : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 4)
  let φ : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 8)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  have hφ_pos : 0 < φ := Real.rpow_pos_of_pos (by norm_num) _
  have hτ_le_one : τ ≤ 1 := by
    calc τ = (2 : ℝ) ^ (-(n : ℝ) / 4) := rfl
      _ ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hτ_le : τ ≤ φ / (8 * (p : ℝ)) := tau_le_phi_div_eight_p hp hn
  have hp_bound : (p : ℝ) ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (τ * (2 : ℝ) ^ n) :=
    p_le_one_twelfth_two_rpow hp hn
  by_cases htop : eDcc (composeGadget f (eqGadget n)) = ⊤
  · rw [htop]
    have : (20 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by norm_num)
    rw [this]
    exact le_top
  · obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hD]
    have hex : ∃ π : Protocol (Fin p → BitString n) (Fin p → BitString n) C,
        (∀ x y, (∃ c, composeGadget f (eqGadget n) x y c) →
          composeGadget f (eqGadget n) x y (π.run x y)) ∧ π.depth ≤ D := by
      by_contra hno
      push Not at hno
      have hge : ((D + 1 : ℕ) : ℕ∞) ≤ eDcc (composeGadget f (eqGadget n)) := by
        rw [le_eDcc_iff]
        intro π hπ
        exact_mod_cast Nat.succ_le_of_lt (hno π hπ)
      rw [← hD] at hge
      have : D + 1 ≤ D := by exact_mod_cast hge
      omega
    obtain ⟨π, hπ, hdep⟩ := hex
    obtain ⟨t, ht_run, ht_bd⟩ := simulateProtocol hpos_p hτ_pos.le hφ_pos hτ_le hp_bound π
      (Square.full n p) Finset.univ (by simp [Square.full_I]) (Square.full_S_nonempty n p)
      (Square.isThick_full n p Finset.univ hτ_le_one)
    have ht_sol : SolvesTree t f := by
      rw [solvesTree_iff]
      intro z ⟨c, hzc⟩
      obtain ⟨x, _, y, _, heq, hrun⟩ := ht_run z (by simp [Square.full_I]) (by simp [Square.full_I])
      have hcomp : composeGadget f (eqGadget n) x y c := by
        rw [composeGadget_iff]
        simpa [heq] using hzc
      have hsol := hπ x y ⟨c, hcomp⟩
      rw [composeGadget_iff, hrun] at hsol
      simpa [heq] using hsol
    rw [Square.density_full, mul_one] at ht_bd
    have hpow_le : (2 : ℝ) ^ (((n : ℝ) / 10) * (zeroDepth t : ℝ)) ≤
        (2 : ℝ) ^ (2 * (π.depth : ℝ)) := by
      have hbase := two_rpow_div_ten_le_inv_two_phi hn40
      have h1 : (2 : ℝ) ^ (((n : ℝ) / 10) * (zeroDepth t : ℝ)) ≤
          (1 / (2 * φ)) ^ zeroDepth t := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) hbase _
      have h4 : (4 : ℝ) ^ π.depth = (2 : ℝ) ^ (2 * (π.depth : ℝ)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
      have hpos4 : (0 : ℝ) < (4 : ℝ) ^ π.depth := by positivity
      have hmul : (1 / (2 * φ)) ^ zeroDepth t ≤ (4 : ℝ) ^ π.depth := by
        have hinv : (1 / 4 : ℝ) ^ π.depth * (4 : ℝ) ^ π.depth = 1 := by
          rw [← mul_pow]; norm_num
        have hle' := mul_le_mul_of_nonneg_right ht_bd hpos4.le
        have : (1 / 4 : ℝ) ^ π.depth * (1 / (2 * φ)) ^ zeroDepth t * (4 : ℝ) ^ π.depth =
            (1 / (2 * φ)) ^ zeroDepth t := by
          calc (1 / 4 : ℝ) ^ π.depth * (1 / (2 * φ)) ^ zeroDepth t * (4 : ℝ) ^ π.depth
              = ((1 / 4 : ℝ) ^ π.depth * (4 : ℝ) ^ π.depth) * (1 / (2 * φ)) ^ zeroDepth t := by
                ring
            _ = (1 / (2 * φ)) ^ zeroDepth t := by rw [hinv, one_mul]
        linarith
      exact h1.trans (hmul.trans_eq h4)
    have hexp_le : ((n : ℝ) / 10) * (zeroDepth t : ℝ) ≤ 2 * (π.depth : ℝ) := by
      exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_le
    have hnat : n * zeroDepth t ≤ 20 * D := by
      have hR : (n : ℝ) * (zeroDepth t : ℝ) ≤ 20 * (D : ℝ) := by
        have hD_le : (π.depth : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdep
        linarith
      exact_mod_cast hR
    calc (n : ℕ∞) * eD0 f
        ≤ (n : ℕ∞) * (zeroDepth t : ℕ∞) := mul_le_mul_right (eD0_le_zeroDepth ht_sol) _
      _ = ((n * zeroDepth t : ℕ) : ℕ∞) := by norm_cast
      _ ≤ ((20 * D : ℕ) : ℕ∞) := by exact_mod_cast hnat
      _ = 20 * (D : ℕ∞) := by norm_cast

/-- **Theorem 13 (Main Equality Lifting Theorem).** For every relation `f ⊆ {0, 1}^p × C`,
`p ≥ 2`, and `n ≥ 100 · log₂ p`,
`n · D_0^{dt}(f) ≤ 20 · D^{cc}(f ∘ Eq_n)`. -/
theorem theorem_13_lifting_eD0 {p n : ℕ} {C : Type*} (f : BoolRel p C)
    (hp : 2 ≤ p) (hn : 100 * Real.logb 2 (p : ℝ) ≤ (n : ℝ)) :
    (n : ℕ∞) * eD0 f ≤ 20 * eDcc (composeGadget f (eqGadget n)) := by
  have hlog_nonneg : 0 ≤ Real.logb 2 (p : ℝ) := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast (show 1 ≤ p by omega)
  exact theorem_13_lifting_eD0_forty f hp (by linarith)

/-- Exact lifting bound in the small-dimension regime `p ≤ 1`:
`n · D_0^{dt}(f) ≤ D^{cc}(f ∘ Eq_n)`. -/
theorem theorem_13_lifting_eD0_le_one {p n : ℕ} {C : Type*} (f : BoolRel p C) (hp : p ≤ 1) :
    (n : ℕ∞) * eD0 f ≤ eDcc (composeGadget f (eqGadget n)) := by
  by_cases hC : Nonempty C
  · obtain ⟨c_def⟩ := hC
    by_cases hp0 : p = 0
    · subst hp0
      by_cases hdom : ∃ c, f Fin.elim0 c
      · obtain ⟨c, hc⟩ := hdom
        have hsol : SolvesTree (DecisionTree.leaf c) f := by
          rw [solvesTree_iff]
          intro z _
          have hz : z = Fin.elim0 := funext fun i => i.elim0
          simpa [hz] using hc
        have h0 : eD0 f = 0 := le_antisymm ((eD0_le_zeroDepth hsol).trans (by simp)) zero_le
        rw [h0, mul_zero]
        exact zero_le
      · have hsol : SolvesTree (DecisionTree.leaf c_def) f := by
          rw [solvesTree_iff]
          intro z h
          have hz : z = Fin.elim0 := funext fun i => i.elim0
          exact absurd (hz ▸ h) hdom
        have h0 : eD0 f = 0 := le_antisymm ((eD0_le_zeroDepth hsol).trans (by simp)) zero_le
        rw [h0, mul_zero]
        exact zero_le
    · have hp1 : p = 1 := by omega
      subst hp1
      let z₀ : Fin 1 → Bool := fun _ => false
      let z₁ : Fin 1 → Bool := fun _ => true
      by_cases hcommon : ∃ c : C, ((∃ b, f z₀ b) → f z₀ c) ∧ ((∃ b, f z₁ b) → f z₁ c)
      · obtain ⟨c, hc0, hc1⟩ := hcommon
        have hsol : SolvesTree (DecisionTree.leaf c) f := by
          rw [solvesTree_iff]
          intro z hz
          cases h : z 0
          · have hz_eq : z = z₀ := funext fun i => by fin_cases i; exact h
            rw [hz_eq] at hz ⊢
            exact hc0 hz
          · have hz_eq : z = z₁ := funext fun i => by fin_cases i; exact h
            rw [hz_eq] at hz ⊢
            exact hc1 hz
        have h0 : eD0 f = 0 := le_antisymm ((eD0_le_zeroDepth hsol).trans (by simp)) zero_le
        rw [h0, mul_zero]
        exact zero_le
      · have hdom0 : ∃ b, f z₀ b := by
          by_contra hno
          by_cases hdom1 : ∃ b, f z₁ b
          · obtain ⟨b, hb⟩ := hdom1
            exact hcommon ⟨b, fun h => absurd h hno, fun _ => hb⟩
          · exact hcommon ⟨c_def, fun h => absurd h hno, fun h => absurd h hdom1⟩
        obtain ⟨c₀, hc₀⟩ := hdom0
        have hdom1 : ∃ b, f z₁ b := by
          by_contra hno
          exact hcommon ⟨c₀, fun _ => hc₀, fun h => absurd h hno⟩
        obtain ⟨c₁, hc₁⟩ := hdom1
        have hdisj : ∀ c, f z₀ c → ¬ f z₁ c := by
          intro c h0 h1
          exact hcommon ⟨c, fun _ => h0, fun _ => h1⟩
        have hsol1 : SolvesTree
            (DecisionTree.node (0 : Fin 1) (DecisionTree.leaf c₀) (DecisionTree.leaf c₁)) f := by
          rw [solvesTree_iff]
          intro z _
          simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
          cases h : z 0
          · have hz_eq : z = z₀ := funext fun i => by fin_cases i; exact h
            simpa [hz_eq] using hc₀
          · have hz_eq : z = z₁ := funext fun i => by fin_cases i; exact h
            simpa [hz_eq] using hc₁
        have heD0_le : eD0 f ≤ 1 := by
          refine (eD0_le_zeroDepth hsol1).trans ?_
          simp [zeroDepth_node, zeroDepth_leaf]
        have hcc_ge : (n : ℕ∞) ≤ eDcc (composeGadget f (eqGadget n)) := by
          rw [le_eDcc_iff]
          intro π hπ
          have hinj : Function.Injective (fun x : BitString n =>
              π.leaf (fun _ : Fin 1 => x) (fun _ : Fin 1 => x)) := by
            intro x y hleaf
            dsimp only at hleaf
            by_contra hne
            have hrun_xy : π.run (fun _ => x) (fun _ => y) = π.run (fun _ => x) (fun _ => x) := by
              have hxA : (fun _ : Fin 1 => x) ∈ π.leafAlice (π.leaf (fun _ => x) (fun _ => x)) :=
                Protocol.mem_leafAlice_leaf
              have hyB : (fun _ : Fin 1 => y) ∈ π.leafBob (π.leaf (fun _ => x) (fun _ => x)) := by
                rw [hleaf]; exact Protocol.mem_leafBob_leaf
              rw [Protocol.run_eq_leafOutput (i := π.leaf (fun _ => x) (fun _ => x)) hxA hyB,
                ← Protocol.run_eq_leafOutput_leaf]
            have hxx : f z₁ (π.run (fun _ => x) (fun _ => x)) := by
              have heq1 : (fun _ : Fin 1 => eqGadget n x x) = z₁ := by
                funext _; exact (eqGadget_eq_true_iff x x).mpr rfl
              have hsol := hπ (fun _ => x) (fun _ => x)
                ⟨c₁, (composeGadget_iff ..).mpr (by simpa [heq1] using hc₁)⟩
              rw [composeGadget_iff] at hsol
              simpa [heq1] using hsol
            have hxy : f z₀ (π.run (fun _ => x) (fun _ => y)) := by
              have heq0 : (fun _ : Fin 1 => eqGadget n x y) = z₀ := by
                funext _; exact (eqGadget_eq_false_iff x y).mpr hne
              have hsol := hπ (fun _ => x) (fun _ => y)
                ⟨c₀, (composeGadget_iff ..).mpr (by simpa [heq0] using hc₀)⟩
              rw [composeGadget_iff] at hsol
              simpa [heq0] using hsol
            rw [hrun_xy] at hxy
            exact hdisj _ hxy hxx
          have hcard_le : 2 ^ n ≤ 2 ^ π.depth := by
            calc 2 ^ n = Fintype.card (BitString n) := BitString.card.symm
              _ ≤ Fintype.card (Fin π.leafCount) := Fintype.card_le_of_injective _ hinj
              _ = π.leafCount := Fintype.card_fin _
              _ ≤ 2 ^ π.depth := Protocol.leafCount_le_two_pow_depth π
          have hnd : n ≤ π.depth := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le
          exact_mod_cast hnd
        calc (n : ℕ∞) * eD0 f
            ≤ (n : ℕ∞) * 1 := mul_le_mul_right heD0_le _
          _ = (n : ℕ∞) := mul_one _
          _ ≤ eDcc (composeGadget f (eqGadget n)) := hcc_ge
  · have htop : eDcc (composeGadget f (eqGadget n)) = ⊤ := by
      rw [eq_top_iff, le_eDcc_iff]
      intro π _
      exact False.elim (hC ⟨π.run (fun _ _ => false) (fun _ _ => false)⟩)
    rw [htop]
    exact le_top

/-! ### Theorem 8: Lifting log-leaf-count to communication complexity -/

/-- **Theorem 8.** For every relation `f ⊆ {0, 1}^p × C` with `p ≥ 2`, `n ≥ 100 · log₂ p`,
finite leaf complexity `L = L^{dt}(f)`, and finite communication complexity
`D = D^{cc}(f ∘ Eq_n)`,
`n · (log₂ L / log₂ p) ≤ 40 · D`. -/
theorem theorem_8_lifting_log_eLdt {p n L D : ℕ} {C : Type*} (f : BoolRel p C)
    (hp : 2 ≤ p) (hn : 100 * Real.logb 2 (p : ℝ) ≤ (n : ℝ))
    (hL : eLdt f = (L : ℕ∞)) (hD : eDcc (composeGadget f (eqGadget n)) = (D : ℕ∞)) :
    (n : ℝ) * (Real.logb 2 (L : ℝ) / Real.logb 2 (p : ℝ)) ≤ 40 * (D : ℝ) := by
  have h13 := theorem_13_lifting_eD0 f hp hn
  rw [hD] at h13
  have hn_pos : 0 < n := by
    have : 40 ≤ n := forty_le_of_log_bound hp (by
      have : 0 ≤ Real.logb 2 (p : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ p by omega))
      linarith)
    omega
  have hd_ne_top : eD0 f ≠ ⊤ := by
    intro htop
    rw [htop, ENat.mul_top (by exact_mod_cast hn_pos.ne')] at h13
    have : (⊤ : ℕ∞) ≤ ((20 * D : ℕ) : ℕ∞) := by simpa using h13
    exact ENat.natCast_ne_top (20 * D) (top_unique this)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hd_ne_top
  rw [← hd] at h13
  have hnd : n * d ≤ 20 * D := by
    have : ((n * d : ℕ) : ℕ∞) ≤ ((20 * D : ℕ) : ℕ∞) := by simpa using h13
    exact_mod_cast this
  have hlogp_pos : 0 < Real.logb 2 (p : ℝ) := by
    calc (0 : ℝ) < 1 := by norm_num
      _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (p : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp)
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨t, ht, htz⟩ := eD0_le_nat_iff.mp hd.symm.le
    have hleaf1 : t.leafCount = 1 := by
      cases t with
      | leaf c => rfl
      | node i l r => simp only [zeroDepth_node] at htz; omega
    have hL_le1 : L ≤ 1 := by
      have : (L : ℕ∞) ≤ (1 : ℕ∞) := by
        rw [← hL]
        exact (eLdt_le_leafCount ht).trans_eq (by exact_mod_cast hleaf1)
      exact_mod_cast this
    have hlogL_nonpos : Real.logb 2 (L : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL_le1 with rfl | rfl
      · simp
      · simp
    have hdiv_nonpos : Real.logb 2 (L : ℝ) / Real.logb 2 (p : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlogL_nonpos hlogp_pos.le
    have hlhs_nonpos : (n : ℝ) * (Real.logb 2 (L : ℝ) / Real.logb 2 (p : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hdiv_nonpos
    linarith [show (0 : ℝ) ≤ 40 * (D : ℝ) by positivity]
  · have h12 := lemma_12_log_eLdt_div_log_sub_one_le hp f hd.symm hL
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hdiv_le : Real.logb 2 (L : ℝ) / Real.logb 2 (p : ℝ) ≤ 2 * (d : ℝ) := by linarith
    have hndR : (n : ℝ) * (d : ℝ) ≤ 20 * (D : ℝ) := by exact_mod_cast hnd
    calc (n : ℝ) * (Real.logb 2 (L : ℝ) / Real.logb 2 (p : ℝ))
        ≤ (n : ℝ) * (2 * (d : ℝ)) := by gcongr
      _ = 2 * ((n : ℝ) * (d : ℝ)) := by ring
      _ ≤ 2 * (20 * (D : ℝ)) := by linarith
      _ = 40 * (D : ℝ) := by ring

/-! ### Corollary 15: Lifting AND-decision-tree complexity -/

/-- **Corollary 15 (Exact `⌈log₂(p+1)⌉` form).** For every relation `f ⊆ {0, 1}^p × C` with
`[Nonempty C]`, `p ≥ 2`, and `n ≥ 100 · log₂ p`,
`n · D_{AND}^{dt}(f) ≤ 20 · ⌈log₂(p + 1)⌉ · D^{cc}(f ∘ Eq_n)`. -/
theorem corollary_15_lifting_eDand {p n : ℕ} {C : Type*} [Nonempty C] (f : BoolRel p C)
    (hp : 2 ≤ p) (hn : 100 * Real.logb 2 (p : ℝ) ≤ (n : ℝ)) :
    (n : ℕ∞) * eDand f ≤
      20 * (Nat.clog 2 (p + 1) : ℕ∞) * eDcc (composeGadget f (eqGadget n)) := by
  have h11 := lemma_11_eDand_le_clog_mul_eD0 f
  have h13 := theorem_13_lifting_eD0 f hp hn
  calc (n : ℕ∞) * eDand f
      ≤ (n : ℕ∞) * ((Nat.clog 2 (p + 1) : ℕ∞) * eD0 f) := mul_le_mul_right h11 _
    _ = (Nat.clog 2 (p + 1) : ℕ∞) * ((n : ℕ∞) * eD0 f) := by ring
    _ ≤ (Nat.clog 2 (p + 1) : ℕ∞) * (20 * eDcc (composeGadget f (eqGadget n))) :=
        mul_le_mul_right h13 _
    _ = 20 * (Nat.clog 2 (p + 1) : ℕ∞) * eDcc (composeGadget f (eqGadget n)) := by ring

/-- **Corollary 15 (Real logarithmic form).** Under the hypotheses of Corollary 15, for finite
`d = D_{AND}^{dt}(f)` and `D = D^{cc}(f ∘ Eq_n)`,
`n · (d / log₂ p) ≤ 40 · D`. -/
theorem corollary_15_lifting_eDand_real {p n d D : ℕ} {C : Type*} [Nonempty C] (f : BoolRel p C)
    (hp : 2 ≤ p) (hn : 100 * Real.logb 2 (p : ℝ) ≤ (n : ℝ))
    (hd : eDand f = (d : ℕ∞)) (hD : eDcc (composeGadget f (eqGadget n)) = (D : ℕ∞)) :
    (n : ℝ) * ((d : ℝ) / Real.logb 2 (p : ℝ)) ≤ 40 * (D : ℝ) := by
  have h15 := corollary_15_lifting_eDand f hp hn
  rw [hd, hD] at h15
  have hnat : n * d ≤ 20 * Nat.clog 2 (p + 1) * D := by
    have : ((n * d : ℕ) : ℕ∞) ≤ ((20 * Nat.clog 2 (p + 1) * D : ℕ) : ℕ∞) := by
      simpa [mul_assoc] using h15
    exact_mod_cast this
  have hclog_le : (Nat.clog 2 (p + 1) : ℝ) ≤ 2 * Real.logb 2 (p : ℝ) := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (p : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp)
    have hpos : 0 < Nat.clog 2 (p + 1) := Nat.clog_pos (by norm_num) (by omega)
    have hprev_lt : 2 ^ (Nat.clog 2 (p + 1) - 1) < p + 1 := by
      by_contra hge
      push Not at hge
      have hle : Nat.clog 2 (p + 1) ≤ Nat.clog 2 (p + 1) - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
      omega
    have hprev_le : 2 ^ (Nat.clog 2 (p + 1) - 1) ≤ p := by omega
    have hlog_prev : ((Nat.clog 2 (p + 1) - 1 : ℕ) : ℝ) ≤ Real.logb 2 (p : ℝ) := by
      have hpow_log : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 (p + 1) - 1)) =
          ((Nat.clog 2 (p + 1) - 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [← hpow_log]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hprev_le)
    have hsub : ((Nat.clog 2 (p + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (p + 1) : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ Nat.clog 2 (p + 1) by omega), Nat.cast_one]
    linarith
  have hlogp_pos : 0 < Real.logb 2 (p : ℝ) := by
    calc (0 : ℝ) < 1 := by norm_num
      _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (p : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp)
  have hR : (n : ℝ) * (d : ℝ) ≤ 20 * (Nat.clog 2 (p + 1) : ℝ) * (D : ℝ) := by exact_mod_cast hnat
  rw [mul_div_assoc', div_le_iff₀ hlogp_pos]
  calc (n : ℝ) * (d : ℝ)
      ≤ 20 * (Nat.clog 2 (p + 1) : ℝ) * (D : ℝ) := hR
    _ ≤ 20 * (2 * Real.logb 2 (p : ℝ)) * (D : ℝ) := by gcongr
    _ = 40 * (D : ℝ) * Real.logb 2 (p : ℝ) := by ring

/-! ### Corollary 16: Lifting for the Disjointness gadget `Disj_n` -/

/-- Alice's coordinate encoding reducing `Eq_{n/2}` to `Disj_n`: bit `b` maps to `(b, ¬b)`
(padded with `false` if `n` is odd). -/
private def eqToDisjAlice (n : ℕ) (u : BitString (n / 2)) : BitString n :=
  fun j =>
    if h : j.1 < 2 * (n / 2) then
      if j.1 % 2 = 0 then u ⟨j.1 / 2, by omega⟩ else !(u ⟨j.1 / 2, by omega⟩)
    else false

/-- Bob's coordinate encoding reducing `Eq_{n/2}` to `Disj_n`: bit `b` maps to `(¬b, b)`
(padded with `false` if `n` is odd). -/
private def eqToDisjBob (n : ℕ) (v : BitString (n / 2)) : BitString n :=
  fun j =>
    if h : j.1 < 2 * (n / 2) then
      if j.1 % 2 = 0 then !(v ⟨j.1 / 2, by omega⟩) else v ⟨j.1 / 2, by omega⟩
    else false

private theorem disjGadget_eqToDisj (n : ℕ) (u v : BitString (n / 2)) :
    disjGadget n (eqToDisjAlice n u) (eqToDisjBob n v) = eqGadget (n / 2) u v := by
  apply Bool.eq_iff_iff.mpr
  rw [disjGadget_eq_true_iff, eqGadget_eq_true_iff]
  constructor
  · intro hdisj
    funext k
    have hk := k.2
    have h0 : 2 * k.1 < 2 * (n / 2) := by omega
    have h1 : 2 * k.1 + 1 < 2 * (n / 2) := by omega
    have h0n : 2 * k.1 < n := by omega
    have h1n : 2 * k.1 + 1 < n := by omega
    have hA0 := hdisj ⟨2 * k.1, h0n⟩
    have hA1 := hdisj ⟨2 * k.1 + 1, h1n⟩
    simp only [eqToDisjAlice, eqToDisjBob, h0, h1, ↓reduceDIte, Nat.mul_mod_right, ↓reduceIte,
      show (2 * k.1 + 1) % 2 ≠ 0 by omega,
      show (⟨2 * k.1 / 2, by omega⟩ : Fin (n / 2)) = k by ext; dsimp; omega,
      show (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin (n / 2)) = k by ext; dsimp; omega] at hA0 hA1
    cases hu : u k <;> cases hv : v k <;> simp_all
  · rintro rfl j hj
    simp only [eqToDisjAlice, eqToDisjBob] at hj ⊢
    split_ifs at hj ⊢ with hlt heven
    · simp [hj]
    · cases h : u ⟨j.1 / 2, by omega⟩ <;> simp_all

/-- Reduction `D^{cc}(f ∘ Eq_{n/2}) ≤ D^{cc}(f ∘ Disj_n)`. -/
theorem eDcc_eq_half_le_eDcc_disj {p n : ℕ} {C : Type*} (f : BoolRel p C) :
    eDcc (composeGadget f (eqGadget (n / 2))) ≤ eDcc (composeGadget f (disjGadget n)) := by
  rw [le_eDcc_iff]
  intro π hπ
  let π' : Protocol (Fin p → BitString (n / 2)) (Fin p → BitString (n / 2)) C :=
    π.comap (fun (x : Fin p → BitString (n / 2)) i => eqToDisjAlice n (x i))
      (fun (y : Fin p → BitString (n / 2)) i => eqToDisjBob n (y i))
  have hsol : ∀ x y, (∃ c, composeGadget f (eqGadget (n / 2)) x y c) →
      composeGadget f (eqGadget (n / 2)) x y (π'.run x y) := by
    intro x y ⟨c, hc⟩
    rw [composeGadget_iff] at hc ⊢
    rw [Protocol.run_comap]
    have hdom : ∃ b, composeGadget f (disjGadget n)
        (fun i => eqToDisjAlice n (x i)) (fun i => eqToDisjBob n (y i)) b :=
      ⟨c, (composeGadget_iff ..).mpr (by simpa [disjGadget_eqToDisj] using hc)⟩
    have hres := hπ (fun i => eqToDisjAlice n (x i)) (fun i => eqToDisjBob n (y i)) hdom
    rw [composeGadget_iff] at hres
    simpa [disjGadget_eqToDisj] using hres
  calc eDcc (composeGadget f (eqGadget (n / 2)))
      ≤ (π'.depth : ℕ∞) := eDcc_le_depth hsol
    _ = (π.depth : ℕ∞) := by rw [Protocol.depth_comap]

/-- **Corollary 16 (Disjointness Lifting Theorem).** For every relation `f ⊆ {0, 1}^p × C`,
`p ≥ 2`, and `n ≥ 100 · log₂ p`,
`n · D_0^{dt}(f) ≤ 41 · D^{cc}(f ∘ Disj_n)`. -/
theorem corollary_16_lifting_disj {p n : ℕ} {C : Type*} (f : BoolRel p C)
    (hp : 2 ≤ p) (hn : 100 * Real.logb 2 (p : ℝ) ≤ (n : ℝ)) :
    (n : ℕ∞) * eD0 f ≤ 41 * eDcc (composeGadget f (disjGadget n)) := by
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (p : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp)
  have hn100 : 100 ≤ n := by
    have : (100 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hhalf_bound : 40 * Real.logb 2 (p : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
    have h2 : n ≤ 2 * (n / 2) + 1 := by omega
    have h2R : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have h13 := theorem_13_lifting_eD0_forty f hp hhalf_bound
  have hred := eDcc_eq_half_le_eDcc_disj (n := n) f
  have hstep : ((n / 2 : ℕ) : ℕ∞) * eD0 f ≤ 20 * eDcc (composeGadget f (disjGadget n)) :=
    h13.trans (mul_le_mul_right hred _)
  by_cases htop : eDcc (composeGadget f (disjGadget n)) = ⊤
  · rw [htop, ENat.mul_top (by norm_num)]
    exact le_top
  · obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hD] at hstep ⊢
    have hhalf_pos : 0 < n / 2 := by omega
    have hd_ne_top : eD0 f ≠ ⊤ := by
      intro ht
      rw [ht, ENat.mul_top (by exact_mod_cast hhalf_pos.ne')] at hstep
      have : (⊤ : ℕ∞) ≤ ((20 * D : ℕ) : ℕ∞) := by simpa using hstep
      exact ENat.natCast_ne_top (20 * D) (top_unique this)
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hd_ne_top
    rw [← hd] at hstep ⊢
    have hnat : (n / 2) * d ≤ 20 * D := by
      have : (((n / 2) * d : ℕ) : ℕ∞) ≤ ((20 * D : ℕ) : ℕ∞) := by simpa using hstep
      exact_mod_cast this
    have h20n : 20 * n ≤ 41 * (n / 2) := by omega
    have hfinal : n * d ≤ 41 * D := by
      have hmul : 20 * (n * d) ≤ 20 * (41 * D) := by
        calc 20 * (n * d) = (20 * n) * d := by ring
          _ ≤ (41 * (n / 2)) * d := Nat.mul_le_mul_right d h20n
          _ = 41 * ((n / 2) * d) := by ring
          _ ≤ 41 * (20 * D) := Nat.mul_le_mul_left 41 hnat
          _ = 20 * (41 * D) := by ring
      omega
    exact_mod_cast hfinal

/-! ### Corollary 17: Parity decision trees for `f ∘ NOR_n` -/

private theorem parityOn_xor {ι : Type*} (Q : Finset ι) (a b : ι → Bool) :
    parityOn Q (fun i => a i ^^ b i) = (parityOn Q a ^^ parityOn Q b) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [parityOn]
  | insert x s hx ih =>
    rw [parityOn_insert hx, parityOn_insert hx, parityOn_insert hx, ih]
    cases a x <;> cases b x <;> cases parityOn s a <;> cases parityOn s b <;> rfl

/-- Simulate a parity decision tree for `F ∘ XOR_2` using 2 bits of communication per parity
query: Alice sends the parity of her bits on `Q`, Bob sends the parity of his bits on `Q`, and
both parties know the XOR of the two parities. -/
private def parityTreeToProtocol {p n : ℕ} {C : Type*} :
    ParityDecisionTree (Fin p × Fin n) C →
      Protocol (Fin p → BitString n) (Fin p → BitString n) C
  | .leaf c => Protocol.output c
  | .node Q t₀ t₁ =>
    let p₀ := parityTreeToProtocol t₀
    let p₁ := parityTreeToProtocol t₁
    Protocol.alice (fun x => parityOn Q fun ij => x ij.1 ij.2)
      (Protocol.bob (fun y => parityOn Q fun ij => y ij.1 ij.2) p₀ p₁)
      (Protocol.bob (fun y => parityOn Q fun ij => y ij.1 ij.2) p₁ p₀)

private theorem depth_parityTreeToProtocol {p n : ℕ} {C : Type*}
    (t : ParityDecisionTree (Fin p × Fin n) C) :
    (parityTreeToProtocol t).depth = 2 * t.depth := by
  induction t with
  | leaf c => simp [parityTreeToProtocol, ParityDecisionTree.depth_leaf]
  | node Q t₀ t₁ ih₀ ih₁ =>
    simp only [parityTreeToProtocol, ParityDecisionTree.depth_node, Protocol.depth_alice,
      Protocol.depth_bob, ih₀, ih₁]
    omega

private theorem run_parityTreeToProtocol {p n : ℕ} {C : Type*}
    (t : ParityDecisionTree (Fin p × Fin n) C)
    (x y : Fin p → BitString n) :
    (parityTreeToProtocol t).run x y = t.eval (fun ij => x ij.1 ij.2 ^^ y ij.1 ij.2) := by
  induction t with
  | leaf c => simp [parityTreeToProtocol, ParityDecisionTree.eval_leaf]
  | node Q t₀ t₁ ih₀ ih₁ =>
    simp only [parityTreeToProtocol, ParityDecisionTree.eval_node, Protocol.run_alice,
      Protocol.run_bob, parityOn_xor]
    cases parityOn Q (fun ij => x ij.1 ij.2) <;> cases parityOn Q (fun ij => y ij.1 ij.2) <;>
      simp [ih₀, ih₁]

/-- Communication upper bound by twice parity-decision-tree complexity:
`D^{cc}(f ∘ Eq_n) ≤ 2 · D_⊕^{dt}(f ∘ NOR_n)`. -/
theorem eDcc_eq_le_two_mul_eDparity_nor {p n : ℕ} {C : Type*} (f : BoolRel p C) :
    eDcc (composeGadget f (eqGadget n)) ≤ 2 * eDparity (composeUnary f (norGadget n)) := by
  by_cases htop : eDparity (composeUnary f (norGadget n)) = ⊤
  · rw [htop, ENat.mul_top (by norm_num)]
    exact le_top
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hd]
    have hex : ∃ t : ParityDecisionTree (Fin p × Fin n) C,
        t.Solves (composeUnary f (norGadget n)) ∧ t.depth ≤ d := by
      by_contra hno
      push Not at hno
      have hge : ((d + 1 : ℕ) : ℕ∞) ≤ eDparity (composeUnary f (norGadget n)) := by
        rw [le_eDparity_iff]
        intro t ht
        exact_mod_cast Nat.succ_le_of_lt (hno t ht)
      rw [← hd] at hge
      have : d + 1 ≤ d := by exact_mod_cast hge
      omega
    obtain ⟨t, ht_sol, ht_dep⟩ := hex
    have hπ_sol : ∀ x y, (∃ c, composeGadget f (eqGadget n) x y c) →
        composeGadget f (eqGadget n) x y ((parityTreeToProtocol t).run x y) := by
      intro x y ⟨c, hc⟩
      rw [composeGadget_iff] at hc ⊢
      rw [run_parityTreeToProtocol]
      have hnor_eq : ∀ i, norGadget n (fun j => x i j ^^ y i j) = eqGadget n (x i) (y i) :=
        fun i => norGadget_add_eq_eqGadget (x i) (y i)
      have hdom : ∃ b, composeUnary f (norGadget n) (fun ij => x ij.1 ij.2 ^^ y ij.1 ij.2) b :=
        ⟨c, (composeUnary_iff ..).mpr (by simpa [hnor_eq] using hc)⟩
      have hres := (ParityDecisionTree.solves_iff t _).mp ht_sol _ hdom
      rw [composeUnary_iff] at hres
      simpa [hnor_eq] using hres
    calc eDcc (composeGadget f (eqGadget n))
        ≤ ((parityTreeToProtocol t).depth : ℕ∞) := eDcc_le_depth hπ_sol
      _ = ((2 * t.depth : ℕ) : ℕ∞) := by rw [depth_parityTreeToProtocol]
      _ ≤ ((2 * d : ℕ) : ℕ∞) := by exact_mod_cast Nat.mul_le_mul_left 2 ht_dep
      _ = 2 * (d : ℕ∞) := by norm_cast

/-- **Corollary 17 (Parity Decision Tree Lifting for `NOR_n`).** For every relation
`f ⊆ {0, 1}^p × C`, `p ≥ 2`, and `n ≥ 100 · log₂ p`,
`n · D_0^{dt}(f) ≤ 40 · D_⊕^{dt}(f ∘ NOR_n)`. -/
theorem corollary_17_lifting_parity_nor {p n : ℕ} {C : Type*} (f : BoolRel p C)
    (hp : 2 ≤ p) (hn : 100 * Real.logb 2 (p : ℝ) ≤ (n : ℝ)) :
    (n : ℕ∞) * eD0 f ≤ 40 * eDparity (composeUnary f (norGadget n)) := by
  have h13 := theorem_13_lifting_eD0 f hp hn
  have h2 := eDcc_eq_le_two_mul_eDparity_nor (n := n) f
  calc (n : ℕ∞) * eD0 f
      ≤ 20 * eDcc (composeGadget f (eqGadget n)) := h13
    _ ≤ 20 * (2 * eDparity (composeUnary f (norGadget n))) := mul_le_mul_right h2 _
    _ = 40 * eDparity (composeUnary f (norGadget n)) := by ring

/-- Parity tree testing whether all listed subsets have even parity. -/
private def parityAllEvenList {ι : Type*} :
    List (Finset ι) → ParityDecisionTree ι Bool
  | [] => .leaf true
  | Q :: Qs => .node Q (parityAllEvenList Qs) (.leaf false)

private theorem depth_parityAllEvenList {ι : Type*} (Qs : List (Finset ι)) :
    (parityAllEvenList Qs).depth ≤ Qs.length := by
  induction Qs with
  | nil => simp [parityAllEvenList, ParityDecisionTree.depth_leaf]
  | cons Q Qs ih =>
    simp only [parityAllEvenList, ParityDecisionTree.depth_node, ParityDecisionTree.depth_leaf,
      List.length_cons]
    omega

private theorem eval_parityAllEvenList {ι : Type*} (Qs : List (Finset ι)) (w : ι → Bool) :
    (parityAllEvenList Qs).eval w = decide (∀ Q ∈ Qs, parityOn Q w = false) := by
  induction Qs with
  | nil => simp [parityAllEvenList, ParityDecisionTree.eval_leaf]
  | cons Q Qs ih =>
    simp only [parityAllEvenList, ParityDecisionTree.eval_node, ParityDecisionTree.eval_leaf, ih]
    cases hQ : parityOn Q w
    · simp [hQ]
    · simp [hQ]

/-- **Section 2 remark (line 217):** For the counterexample relation `f` (`counterexampleRel p`),
`D_⊕^{dt}(f ∘ NOR_n) ≤ n` by querying the `n` column parities. -/
theorem counterexample_eDparity_nor_le (p n : ℕ) :
    eDparity (composeUnary (counterexampleRel p) (norGadget n)) ≤ (n : ℕ∞) := by
  let colSet : Fin n → Finset (Fin p × Fin n) :=
    fun j => Finset.univ.image (fun i : Fin p => (i, j))
  let t : ParityDecisionTree (Fin p × Fin n) Bool :=
    parityAllEvenList ((List.finRange n).map colSet)
  have hdep : t.depth ≤ n := by
    calc t.depth ≤ ((List.finRange n).map colSet).length := depth_parityAllEvenList _
      _ = n := by simp
  have hparity_col : ∀ (w : Fin p × Fin n → Bool) (j : Fin n),
      parityOn (colSet j) w = parityOn Finset.univ (fun i : Fin p => w (i, j)) := by
    intro w j
    have hinj : Function.Injective (fun i : Fin p => (i, j)) := fun a b h => by
      injection h
    suffices ∀ s : Finset (Fin p),
        parityOn (s.image fun i => (i, j)) w = parityOn s (fun i => w (i, j)) by
      exact this Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [parityOn]
    | insert a s ha ih =>
      have ha' : (a, j) ∉ s.image (fun i => (i, j)) := by
        intro hmem
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hmem
        exact ha (hinj hab ▸ hb)
      rw [Finset.image_insert, parityOn_insert ha', parityOn_insert ha, ih]
  have hsol : t.Solves (composeUnary (counterexampleRel p) (norGadget n)) := by
    rw [ParityDecisionTree.solves_iff]
    intro w _
    rw [composeUnary_iff, counterexampleRel_iff, eval_parityAllEvenList]
    set z : Fin p → Bool := fun i => norGadget n fun j => w (i, j)
    by_cases hwp : weight z = p
    · have hall_zero : ∀ (i : Fin p) (j : Fin n), w (i, j) = false := by
        intro i j
        have hmem : i ∈ ({k : Fin p | z k = true} : Finset (Fin p)) := by
          have hEq : ({k : Fin p | z k = true} : Finset (Fin p)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa [weight] using hwp)
          rw [hEq]; exact Finset.mem_univ i
        exact (norGadget_eq_true_iff _).mp (Finset.mem_filter.mp hmem).2 j
      have heven : ∀ Q ∈ (List.finRange n).map colSet, parityOn Q w = false := by
        intro Q hQ
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hQ
        rw [hparity_col]
        suffices ∀ s : Finset (Fin p), parityOn s (fun i => w (i, j)) = false from this Finset.univ
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [parityOn]
        | insert a s ha ih =>
          rw [parityOn_insert ha, hall_zero a j, ih]
          rfl
      exact Or.inl ⟨by simp [heven], Or.inl hwp⟩
    · by_cases hwp1 : weight z = p - 1
      · have hfalse_card : ({i : Fin p | z i = false} : Finset (Fin p)).card = 1 := by
          have := card_filter_eq_false_eq_card_sub_weight z
          rw [Fintype.card_fin, hwp1] at this
          have hp1 : 1 ≤ p := by
            by_contra hp0
            have : p = 0 := by omega
            subst this
            exact hwp (by simp [weight])
          omega
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hfalse_card
        have hex_j : ∃ j₀ : Fin n, w (i₀, j₀) = true := by
          have hi₀_f : z i₀ = false := by
            have : i₀ ∈ ({i : Fin p | z i = false} : Finset (Fin p)) := by rw [hi₀]; simp
            exact (Finset.mem_filter.mp this).2
          have hnot : ¬ ∀ j, w (i₀, j) = false := fun hall =>
            Bool.noConfusion (((norGadget_eq_true_iff _).mpr hall).symm.trans hi₀_f)
          push Not at hnot
          obtain ⟨j₀, hj₀⟩ := hnot
          exact ⟨j₀, Bool.eq_true_of_not_eq_false hj₀⟩
        obtain ⟨j₀, hj₀⟩ := hex_j
        have hother_zero : ∀ i, i ≠ i₀ → w (i, j₀) = false := by
          intro i hii₀
          have : i ∉ ({k : Fin p | z k = false} : Finset (Fin p)) := by rw [hi₀]; simp [hii₀]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at this
          exact (norGadget_eq_true_iff _).mp this j₀
        have hodd : parityOn (colSet j₀) w = true := by
          rw [hparity_col]
          have h1 : Finset.univ = insert i₀ (Finset.univ.erase i₀) :=
            (Finset.insert_erase (Finset.mem_univ i₀)).symm
          conv_lhs => rw [h1, parityOn_insert (Finset.notMem_erase i₀ _)]
          rw [hj₀]
          have herase : parityOn (Finset.univ.erase i₀) (fun i => w (i, j₀)) = false := by
            suffices ∀ s : Finset (Fin p), i₀ ∉ s → parityOn s (fun i => w (i, j₀)) = false from
              this _ (Finset.notMem_erase i₀ _)
            intro s hs
            classical
            induction s using Finset.induction_on with
            | empty => simp [parityOn]
            | insert a s ha ih =>
              have hai₀ : a ≠ i₀ := fun h => hs (h ▸ Finset.mem_insert_self a s)
              have hi₀s : i₀ ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
              rw [parityOn_insert ha, hother_zero a hai₀, ih hi₀s]
              rfl
          rw [herase]
          rfl
        exact Or.inr ⟨by simpa using ⟨j₀, hodd⟩, Or.inl hwp1⟩
      · have hlt : weight z < p - 1 := by
          have := weight_le_length z
          omega
        by_cases hev : ∀ Q ∈ (List.finRange n).map colSet, parityOn Q w = false
        · exact Or.inl ⟨by simp [hev], Or.inr hlt⟩
        · push Not at hev
          obtain ⟨Q, hQ, hQne⟩ := hev
          obtain ⟨j₀, _, rfl⟩ := List.mem_map.mp hQ
          exact Or.inr ⟨by simpa using ⟨j₀, Bool.eq_true_of_not_eq_false hQne⟩, Or.inr hlt⟩
  exact (eDparity_le_depth hsol).trans (by exact_mod_cast hdep)

/-! ### Corollary 18: Bob's tea-break puzzle -/

/-- **Corollary 18 (Lower bound).** For Bob's tea-break puzzle `F = teaBreakRel p`,
`p ≥ 2`, and `n ≥ 100 · log₂ p`,
`n · p ≤ 20 · D^{cc}(F ∘ Eq_n)`. -/
theorem corollary_18_teaBreak_lower {p n : ℕ} (hp : 2 ≤ p)
    (hn : 100 * Real.logb 2 (p : ℝ) ≤ (n : ℝ)) :
    (n : ℕ∞) * (p : ℕ∞) ≤ 20 * eDcc (composeGadget (teaBreakRel p) (eqGadget n)) := by
  calc (n : ℕ∞) * (p : ℕ∞)
      ≤ (n : ℕ∞) * eD0 (teaBreakRel p) := mul_le_mul_right (teaBreak_eD0_ge p) _
    _ ≤ 20 * eDcc (composeGadget (teaBreakRel p) (eqGadget n)) :=
        theorem_13_lifting_eD0 (teaBreakRel p) hp hn

/-- **Corollary 18 (Upper bound).** Bob's tea-break puzzle `F ∘ Eq_n` is solved by a trivial
protocol of cost `p · n + 1`: Alice sends all `p` strings of length `n`, and Bob checks whether
all `p` pairs are distinct. -/
theorem corollary_18_teaBreak_upper (p n : ℕ) :
    eDcc (composeGadget (teaBreakRel p) (eqGadget n)) ≤ (p * n + 1 : ℕ) := by
  let flat : (Fin p → BitString n) → BitString (p * n) :=
    fun x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let unflat : BitString (p * n) → (Fin p → BitString n) :=
    fun v i j => v (finProdFinEquiv (i, j))
  have hunflat_flat : ∀ x, unflat (flat x) = x := by
    intro x
    funext i j
    dsimp only [flat, unflat]
    rw [Equiv.symm_apply_apply]
  let π : Protocol (Fin p → BitString n) (Fin p → BitString n) Bool :=
    Protocol.aliceSend (p * n) flat fun a =>
      Protocol.bob (fun y => decide (∀ i : Fin p, unflat a i ≠ y i))
        (Protocol.output false) (Protocol.output true)
  have hdep : π.depth ≤ p * n + 1 :=
    Protocol.depth_aliceSend_le fun _ => by simp
  refine (eDcc_le_depth (π := π) fun x y ⟨c, hc⟩ => ?_).trans (by exact_mod_cast hdep)
  have hrun : π.run x y = decide (∀ i : Fin p, x i ≠ y i) := by
    simp only [π, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output, hunflat_flat]
    cases decide (∀ i : Fin p, x i ≠ y i) <;> rfl
  rw [composeGadget_iff, teaBreakRel_iff] at hc ⊢
  rw [hrun]
  set z : Fin p → Bool := fun i => eqGadget n (x i) (y i)
  rcases hc with ⟨hw0, _⟩ | ⟨hw1, _⟩
  · have hall_ne : ∀ i : Fin p, x i ≠ y i := by
      intro i
      have hzi : z i = false := by
        by_contra hne
        have ht : z i = true := Bool.eq_true_of_not_eq_false hne
        have hpos : 0 < weight z :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩
        omega
      exact (eqGadget_eq_false_iff _ _).mp hzi
    exact Or.inl ⟨hw0, by simp [hall_ne]⟩
  · have hex_eq : ∃ i : Fin p, x i = y i := by
      have hpos : 0 < weight z := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (eqGadget_eq_true_iff _ _).mp (Finset.mem_filter.mp hi).2⟩
    have hnot : ¬ ∀ i : Fin p, x i ≠ y i := by
      intro hall
      obtain ⟨i, hi⟩ := hex_eq
      exact hall i hi
    exact Or.inr ⟨hw1, by simp [hnot]⟩

/-! ### Joint non-vacuity and edge-case witnesses -/

/-- **Joint non-vacuity witness** on the intended domain (`p = 4`, `n = 200`, `teaBreakRel 4`):
all hypotheses of Theorems 8, 13 and Corollaries 15–18 hold simultaneously, yielding explicit
nontrivial finite lower and upper bounds `40 ≤ D^{cc}(F ∘ Eq_{200}) ≤ 801`. -/
theorem lifting_nonvacuous_witness :
    2 ≤ (4 : ℕ) ∧
    100 * Real.logb 2 (4 : ℝ) ≤ (200 : ℝ) ∧
    (40 : ℕ∞) ≤ eDcc (composeGadget (teaBreakRel 4) (eqGadget 200)) ∧
    eDcc (composeGadget (teaBreakRel 4) (eqGadget 200)) ≤ (801 : ℕ) := by
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]
  have hn : 100 * Real.logb 2 (4 : ℝ) ≤ (200 : ℝ) := by rw [hlog4]; norm_num
  have hlow := corollary_18_teaBreak_lower (p := 4) (n := 200) (by norm_num) hn
  have h40 : (40 : ℕ∞) ≤ eDcc (composeGadget (teaBreakRel 4) (eqGadget 200)) := by
    by_cases htop : eDcc (composeGadget (teaBreakRel 4) (eqGadget 200)) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hD] at hlow ⊢
      have : 200 * 4 ≤ 20 * D := by exact_mod_cast hlow
      exact_mod_cast (show 40 ≤ D by omega)
  exact ⟨by norm_num, hn, h40, corollary_18_teaBreak_upper 4 200⟩

/-- **Formalization-note witness (Lemma 30):** A square with `S = ∅` is vacuously `τ`-thick for
any `τ`, yet `A × B = ∅`, showing that `Sq.S.Nonempty` is necessary in Lemma 30. -/
theorem empty_square_vacuously_thick_witness (n p : ℕ) (τ : ℝ) :
    let Sq : Square n p :=
      { I := Finset.univ
        S := ∅
        α := fun _ i => absurd (Finset.mem_univ i.1) (Finset.mem_compl.mp i.2)
        β := fun _ i => absurd (Finset.mem_univ i.1) (Finset.mem_compl.mp i.2)
        dead_ne := fun _ h => absurd h (Finset.notMem_empty _) }
    Sq.IsThick Finset.univ τ ∧ Sq.A = ∅ ∧ Sq.B = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Square.isThick_iff, isThick_iff]
    intro i _ _ t ht
    simp [mem_projErase_iff] at ht
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨_, hs, _⟩ := (Square.mem_A_iff _ x).mp hx
    exact Finset.notMem_empty _ hs
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨_, hs, _⟩ := (Square.mem_B_iff _ y).mp hy
    exact Finset.notMem_empty _ hs

end Papers.lipics_stacs_2019_50
