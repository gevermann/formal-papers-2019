module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee,
and Nguyen Van Tuyen, "Second-order optimality conditions for multiobjective optimization problems
with constraints", arXiv:1909.09795 (v1), https://arxiv.org/abs/1909.09795. Original paper
copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import Papers.arxiv_1909_09795.TangentDescent

import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Second-Order Necessary Optimality Conditions for Constrained Multiobjective Problems

Second-order necessary optimality conditions for weak Pareto efficient solutions of constrained
multiobjective optimization problems `(P)` and `(P₁)` from `arXiv:1909.09795v1` (`main.tex`,
Section 3), including the Dubovitskii–Milyutin multiplier theorem for `(P₁)`, the product-space
reduction for general constraints `(P)`, singleton and first-order Lagrange multiplier corollaries,
and the finite-dimensional KKT specialization.

## Main declarations
- `main_result`, `main_result_singleton`: second-order necessary optimality conditions for `(P₁)`
  (Theorem 3.4, for arbitrary convex `K ⊆ H''(xHat; d)` under surjectivity of `H'(xHat)` and for
  singleton `K = {k₀}` without surjectivity).
- `main_result_1`, `main_result_1_singleton`: second-order necessary optimality conditions for `(P)`
  (Theorem 3.3, via product-space reduction to `(P̃)` on `X × Z`).
- `lagrangeMultipliers_nonempty`: first-order Lagrange multiplier existence at `d = 0` (Remark 3.5).

## Source correspondence
Anchored to `main.tex` (`arXiv:1909.09795v1`, Section 3):
- Theorem 3.4 (`lines 636–762`): `main_result`, `main_result_singleton`.
- Theorem 3.3 (`lines 611–634, 765–777`): `main_result_1`, `main_result_1_singleton`.
- Remark 3.5 (`lines 780–783`): `lagrangeMultipliers_nonempty`.

## Formalization notes
See `README.md` (`## Formalization Notes`), `ErrataCounterexample.lean`, and
`ProductCounterexample.lean` for the Case 2 range-separation condition in Theorems 3.3 and 3.4 when
`K` has more than one point and `H'(xHat)` is not surjective, and the joint sequential compatibility
of `K ×ˢ M` for nonsmooth `(H, G)`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise BigOperators

namespace Papers.arxiv_1909_09795

/-! ### Part 1: Helper Lemmas for Support Functions, Linear Forms, and Separation -/

section Helpers

private lemma supportFun_zero_nonpos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) : supportFun (evalPairing E) S (0 : StrongDual ℝ E) ≤ 0 :=
  (supportFun_le_iff (evalPairing E)).2 fun _ _ ↦ by simp [evalPairing_apply]

private lemma supportFun_zero_eq_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : S.Nonempty) : supportFun (evalPairing E) S (0 : StrongDual ℝ E) = 0 := by
  refine le_antisymm (supportFun_zero_nonpos S) ?_
  obtain ⟨s₀, hs₀⟩ := hS
  simpa [evalPairing_apply] using le_supportFun (evalPairing E) hs₀ (0 : StrongDual ℝ E)

private lemma zero_mem_secondOrderWeakDirDeriv_zero_aux {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (H : X → Y) (x : X) :
    (0 : Y) ∈ secondOrderWeakDirDeriv H x 0 := by
  refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr
    ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun n ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : Y)) atTop (𝓝 0))

private lemma clarkeDirDeriv_congr_nhds_aux {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {g₁ g₂ : X → ℝ} {x : X} (h : g₁ =ᶠ[𝓝 x] g₂) (v : X) :
    clarkeDirDeriv g₁ x v = clarkeDirDeriv g₂ x v := by
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]; refine Filter.limsup_congr ?_
  have hq : Continuous (fun p : X × ℝ ↦ p.1 + p.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have ht : Tendsto (fun p : X × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) :=
    (by simpa using hq.tendsto (x, (0 : ℝ)) : Tendsto _ (𝓝 (x, (0 : ℝ))) (𝓝 x)).mono_left
      ((nhds_prod_eq (x := x) (y := (0 : ℝ))) ▸ Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  filter_upwards [tendsto_fst.eventually h, ht.eventually h] with p hp₁ hp₂
  change g₁ p.1 = g₂ p.1 at hp₁; change g₁ (p.1 + p.2 • v) = g₂ (p.1 + p.2 • v) at hp₂
  rw [hp₁, hp₂]

private lemma clarkeSubdiff_congr_nhds_aux {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {g₁ g₂ : X → ℝ} {x : X} (h : g₁ =ᶠ[𝓝 x] g₂) :
    clarkeSubdiff g₁ x = clarkeSubdiff g₂ x := by
  ext ξ; simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_congr_nhds_aux h]

private lemma eq_zero_of_forall_ge_neg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : StrongDual ℝ E} {c : ℝ} (h : ∀ x : E, 0 ≤ L x + c) : L = 0 := by
  ext x; change L x = 0
  have hge : 0 ≤ L x := le_of_forall_pos_le_add fun ε hε ↦ by
    let t : ℝ := (|c| + 1) / ε
    have ht : 0 < t := div_pos (by positivity) hε
    have htL := h (t • x)
    rw [map_smul, smul_eq_mul] at htL
    have hmul : 0 ≤ t * (L x + ε) := by
      have hc : c ≤ t * ε := by
        dsimp [t]; rw [div_mul_cancel₀ _ hε.ne']; linarith [le_abs_self c]
      nlinarith
    have hpos := nonneg_of_mul_nonneg_right hmul ht
    linarith
  have hle : L x ≤ 0 := by
    have hneg : 0 ≤ L (-x) := le_of_forall_pos_le_add fun ε hε ↦ by
      let t : ℝ := (|c| + 1) / ε
      have ht : 0 < t := div_pos (by positivity) hε
      have htL := h (t • (-x))
      rw [map_smul, smul_eq_mul] at htL
      have hmul : 0 ≤ t * (L (-x) + ε) := by
        have hc : c ≤ t * ε := by
          dsimp [t]; rw [div_mul_cancel₀ _ hε.ne']; linarith [le_abs_self c]
        nlinarith
      have hpos := nonneg_of_mul_nonneg_right hmul ht
      linarith
    rw [map_neg] at hneg; linarith
  exact le_antisymm hle hge

private lemma exists_dual_eq_zero_on_range_of_not_surjective {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X →L[ℝ] Y} (hclosed : IsClosed (Set.range A)) (hnsurj : ¬ Function.Surjective A) :
    ∃ yStar : StrongDual ℝ Y, yStar ≠ 0 ∧ adjointCLM A yStar = 0 := by
  have hnot_mem : ∃ y₀ : Y, y₀ ∉ Set.range A := by
    by_contra hall; push Not at hall; exact hnsurj hall
  obtain ⟨y₀, hy₀⟩ := hnot_mem
  have hconv : Convex ℝ (Set.range A) := A.range.convex
  obtain ⟨L, u, hLu_range, hu_y₀⟩ := geometric_hahn_banach_closed_point hconv hclosed hy₀
  have hL_range : ∀ x : X, L (A x) = 0 := fun x ↦ by
    have hle : L (A x) ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      let t : ℝ := (|u| + 1) / ε
      have ht : 0 < t := div_pos (by positivity) hε
      have hlt := hLu_range (A (t • x)) ⟨t • x, rfl⟩
      rw [map_smul, map_smul, smul_eq_mul] at hlt
      have hu_lt : u < t * ε := by
        dsimp [t]; rw [div_mul_cancel₀ _ hε.ne']; linarith [le_abs_self u]
      have hmul : t * L (A x) < t * ε := hlt.trans hu_lt
      exact ((mul_lt_mul_iff_right₀ ht).mp hmul).le.trans (by linarith)
    have hge : 0 ≤ L (A x) := by
      have hle_neg : L (A (-x)) ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
        let t : ℝ := (|u| + 1) / ε
        have ht : 0 < t := div_pos (by positivity) hε
        have hlt := hLu_range (A (t • (-x))) ⟨t • (-x), rfl⟩
        rw [map_smul, map_smul, smul_eq_mul] at hlt
        have hu_lt : u < t * ε := by
          dsimp [t]; rw [div_mul_cancel₀ _ hε.ne']; linarith [le_abs_self u]
        have hmul : t * L (A (-x)) < t * ε := hlt.trans hu_lt
        exact ((mul_lt_mul_iff_right₀ ht).mp hmul).le.trans (by linarith)
      rw [map_neg, map_neg] at hle_neg; linarith
    exact le_antisymm hle hge
  refine ⟨L, ?_, ?_⟩
  · intro hL0
    have h0 := hLu_range (A 0) ⟨0, rfl⟩
    have hL0' : L 0 = 0 := by simp [hL0]
    have hLy₀ : L y₀ = 0 := by simp [hL0]
    rw [map_zero, hL0'] at h0
    rw [hLy₀] at hu_y₀
    linarith
  · ext x; change adjointCLM A L x = 0; rw [adjointCLM_apply_apply, hL_range x]

private lemma clm_fin_sum_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (L : Fin m → StrongDual ℝ E) (x : E) : (∑ j : Fin m, L j) x = ∑ j : Fin m, L j x :=
  map_sum (ContinuousLinearMap.apply ℝ ℝ x).toLinearMap.toAddMonoidHom L Finset.univ

end Helpers

/-! ### Part 2: Core Dubovitskii–Milyutin Optimality Theorem for `(P₁)` -/

section CoreOptimality

private theorem main_result_regular_nonempty_of_descent {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {D Q : Set X} (hD : IsOpen D) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    {m : ℕ} {f : Fin m → X → ℝ} {H : X → Y} {xHat d : X}
    (hEff : Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D (fun x : X ↦ x) Q H)
      (fun x j ↦ f j x) xHat)
    (hH_strict : HasStrictFDerivAt H (fderiv ℝ H xHat) xHat)
    (hH_surj : Function.Surjective (fderiv ℝ H xHat))
    (hd : d ∈ criticalDirections f H (fun x : X ↦ x) Q xHat)
    (hReg : IsRegularDirection H (fun x : X ↦ x) Q xHat d)
    (hdesc : ∀ j : Fin m, linearizedDescentSet (f j) xHat d ⊆ secondOrderDescentVar D (f j) xHat d)
    {K : Set Y} (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ secondOrderWeakDirDeriv H xHat d) :
    ∃ (μ : Fin m → ℝ) (xStar : StrongDual ℝ X) (yStar : StrongDual ℝ Y),
      (∀ j, 0 ≤ μ j) ∧
      (μ ≠ 0 ∨ xStar ≠ 0 ∨ yStar ≠ 0) ∧
      xStar ∈ dualNormalCone Q xHat ∧
      xStar d = 0 ∧
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
        adjointCLM (fderiv ℝ H xHat) yStar + xStar = 0 ∧
      supportFun (evalPairing Y) K (-yStar) +
        (2 : EReal) * supportFun (evalPairing X) (secondOrderInteriorSet Q xHat d) xStar ≤
        ((∑ j : Fin m, μ j *
          sSup ((fun L : X →L[ℝ] ℝ ↦ L d) ''
            clarkeSecondOrderSubdiff (f j) xHat d) : ℝ) : EReal) := by
  have hx_feas := hEff.mem
  have hxD : xHat ∈ D := (mem_constrainedFeasibleSet_iff.mp hx_feas).1
  have hxQ : xHat ∈ Q := (mem_constrainedFeasibleSet_iff.mp hx_feas).2.1
  have hxH : H xHat = 0 := (mem_constrainedFeasibleSet_iff.mp hx_feas).2.2
  have hd_crit := mem_criticalDirections_id_iff.mp hd
  have hQ_ne : (secondOrderInteriorSet Q xHat d).Nonempty := (isRegularDirection_id_iff.mp hReg).2
  by_cases hcase1 : ∃ j₀ : Fin m, ¬ (linearizedDescentSet (f j₀) xHat d).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hcase1
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hj₀
    set S₀ : ℝ := sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff (f j₀) xHat d)
    have hge_all : ∀ w : X, 0 ≤ gateauxDeriv ℝ (f j₀) xHat w + (1 / 2 : ℝ) * S₀ := fun w ↦ by
      have hnot := hj₀ w
      rw [mem_linearizedDescentSet_iff, not_lt] at hnot
      exact hnot
    have hf'_zero : gateauxDeriv ℝ (f j₀) xHat = 0 :=
      eq_zero_of_forall_ge_neg (c := (1 / 2 : ℝ) * S₀) hge_all
    have hS₀_nonneg : 0 ≤ S₀ := by
      have h0 := hge_all 0
      rw [hf'_zero, zero_apply, zero_add] at h0
      linarith
    refine ⟨Pi.single j₀ 1, 0, 0, fun j ↦ ?_, Or.inl ?_, zero_mem_dualNormalCone hxQ,
      by simp, ?_, ?_⟩
    · by_cases hjj : j = j₀
      · subst hjj; simp
      · simp [hjj]
    · intro h0
      have h1 : (Pi.single j₀ (1 : ℝ) : Fin m → ℝ) j₀ = 0 := congrFun h0 j₀
      simp at h1
    · ext x
      simp [hf'_zero]
    · rw [neg_zero, supportFun_zero_eq_zero hQ_ne, supportFun_zero_eq_zero hK_ne]
      have hsum_eq : (∑ j : Fin m, (Pi.single j₀ (1 : ℝ) : Fin m → ℝ) j *
          sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff (f j) xHat d)) = S₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [S₀]
        · intro j _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
      rw [hsum_eq]
      calc (0 : EReal) + (2 : EReal) * 0 = 0 := by simp
        _ ≤ (S₀ : EReal) := EReal.coe_nonneg.2 hS₀_nonneg
  · push Not at hcase1
    let W_Q : Set X := secondOrderInteriorSet Q xHat d
    let K_half : Set Y := (-(1 / 2 : ℝ)) • K
    let W_H : Set X := {w : X | fderiv ℝ H xHat w ∈ K_half}
    let C : Fin (m + 2) → Set X :=
      Fin.lastCases W_H (Fin.lastCases W_Q fun j : Fin m ↦ linearizedDescentSet (f j) xHat d)
    have hNe : ∀ i : Fin (m + 2), (C i).Nonempty :=
      Fin.lastCases
        (by
          simp only [C, Fin.lastCases_last]
          obtain ⟨k₀, hk₀⟩ := hK_ne
          obtain ⟨w₀, hw₀⟩ := hH_surj ((-(1 / 2 : ℝ)) • k₀)
          exact ⟨w₀, show fderiv ℝ H xHat w₀ ∈ K_half from hw₀ ▸ ⟨k₀, hk₀, rfl⟩⟩)
        (Fin.lastCases
          (by simpa [C, W_Q] using hQ_ne)
          (fun j ↦ by simpa [C] using hcase1 j))
    have hConv : ∀ i : Fin (m + 2), Convex ℝ (C i) :=
      Fin.lastCases
        (by
          simp only [C, Fin.lastCases_last]
          exact (hK_conv.smul (-(1 / 2 : ℝ))).linear_preimage (fderiv ℝ H xHat).toLinearMap)
        (Fin.lastCases
          (by simpa [C, W_Q] using convex_secondOrderInteriorSet hQ_conv xHat d)
          (fun j ↦ by simpa [C] using convex_linearizedDescentSet (f j) xHat d))
    have hOpen : ∀ i : Fin (m + 2), i.val + 1 < m + 2 → IsOpen (C i) :=
      Fin.lastCases
        (fun hlt ↦ False.elim (by simp at hlt))
        (Fin.lastCases
          (fun _ ↦ by simpa [C, W_Q] using isOpen_secondOrderInteriorSet Q xHat d)
          (fun j _ ↦ by simpa [C] using isOpen_linearizedDescentSet (f j) xHat d))
    have hEmpty : (⋂ i : Fin (m + 2), C i) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Set.mem_iInter] at hw
      have hw_f : w ∈ ⋂ j : Fin m, secondOrderDescentVar D (f j) xHat d :=
        Set.mem_iInter.mpr fun j ↦ hdesc j (by simpa [C] using hw j.castSucc.castSucc)
      have hw_Q : w ∈ secondOrderAdmissibleVar {x ∈ D | x ∈ Q} xHat d := by
        rw [secondOrderAdmissibleVar_inter_eq_secondOrderInteriorSet hD hxD d]
        simpa [C, W_Q] using hw (Fin.last m).castSucc
      have hw_H : w ∈ secondOrderTangentVar {x ∈ D | H x = 0} xHat d := by
        rw [mem_secondOrderTangentVar_inter_zeroSet_iff_neg_two_smul hD hxD hxH hH_strict hH_surj]
        refine ⟨hd_crit.2.1, ?_⟩
        have hwH : fderiv ℝ H xHat w ∈ K_half := by simpa [C, W_H] using hw (Fin.last (m + 1))
        rcases hwH with ⟨k₀, hk₀, hEq⟩
        have hk_eq : -(2 : ℝ) • fderiv ℝ H xHat w = k₀ := by
          rw [← hEq, smul_smul]; norm_num
        exact hk_eq ▸ hK_sub hk₀
      have hdisj := iInter_secondOrderDescentVar_inter_eq_empty hEff d
      rw [Set.eq_empty_iff_forall_notMem] at hdisj
      exact hdisj w ⟨⟨hw_f, hw_Q⟩, hw_H⟩
    obtain ⟨φ, ⟨i₀, hi₀_nonconst⟩, hsum_zero, hφ_adj⟩ :=
      (iInter_eq_empty_iff_exists_adjointSet_sum_zero (by omega : 0 < m + 2) hNe hConv hOpen).mp
        hEmpty
    let S : Fin m → ℝ := fun j ↦
      sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff (f j) xHat d)
    have hμ_ex : ∀ j : Fin m, ∃ μj ≥ (0 : ℝ), ∀ x : X,
        0 ≤ φ j.castSucc.castSucc x + μj * (gateauxDeriv ℝ (f j) xHat x + (1 / 2 : ℝ) * S j) :=
      fun j ↦ by
        let γj : X → ℝ := fun x ↦ gateauxDeriv ℝ (f j) xHat x + (1 / 2 : ℝ) * S j
        have hγ_conv : ConvexOn ℝ Set.univ γj :=
          ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
            dsimp [γj]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            have hlin : a * gateauxDeriv ℝ (f j) xHat x + b * gateauxDeriv ℝ (f j) xHat y +
                (1 / 2 : ℝ) * S j =
                a * (gateauxDeriv ℝ (f j) xHat x + (1 / 2 : ℝ) * S j) +
                b * (gateauxDeriv ℝ (f j) xHat y + (1 / 2 : ℝ) * S j) := by
              linear_combination ((1 / 2 : ℝ) * S j) * hab.symm
            exact hlin.le⟩
        have hsub_eq : {x : X | γj x < 0} = linearizedDescentSet (f j) xHat d := rfl
        have hφ_mem : φ j.castSucc.castSucc ∈ adjointSet {x : X | γj x < 0} := by
          rw [hsub_eq]; simpa [C] using hφ_adj j.castSucc.castSucc
        rw [adjointSet_lt_zero_eq hγ_conv (hsub_eq.symm ▸ hcase1 j)] at hφ_mem
        exact hφ_mem
    choose μ hμ_nonneg hμ_ineq using hμ_ex
    obtain ⟨xStar, tQ, hφQ_eq⟩ := exists_eq_mkContinuousAffine (φ (Fin.last m).castSucc)
    have hφQ_adj : mkContinuousAffine xStar tQ ∈ adjointSet W_Q := by
      rw [← hφQ_eq]; simpa [C, W_Q] using hφ_adj (Fin.last m).castSucc
    have htQ_ge : supportFun (evalPairing X) W_Q xStar ≤ (tQ : EReal) :=
      (supportFun_le_iff (evalPairing X)).2 fun w hw ↦ by
        have h0 := hφQ_adj w hw
        simp only [mkContinuousAffine_apply] at h0
        rw [evalPairing_apply]; exact EReal.coe_le_coe_iff.2 (by linarith)
    have hbdd_Q : BddBelow ((mkContinuousAffine xStar tQ) ''
        posCone (posCone (interior Q - {xHat}) - {d})) := by
      obtain ⟨w₀, hw₀⟩ := hQ_ne
      refine ⟨xStar w₀, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hmem_WQ : w₀ + v ∈ W_Q :=
        closure_secondOrderInteriorSet_add_subset hQ_conv xHat d
          ⟨w₀, subset_closure hw₀, v, hv, rfl⟩
      have h0 := hφQ_adj (w₀ + v) hmem_WQ
      simp only [mkContinuousAffine_apply, map_add] at h0 ⊢
      linarith
    obtain ⟨hxStar_cone, hxStar_d⟩ :=
      (bddBelow_mkContinuousAffine_on_posCone_iff hQ_conv hQ_int hxQ hd_crit.2.2 xStar tQ).mp hbdd_Q
    have hK_half_ne : K_half.Nonempty := hK_ne.image _
    obtain ⟨yStar, hyStar_ineq⟩ := exists_dual_le_of_mem_adjointSet_preimage hH_surj hK_half_ne
      (by simpa [C, W_H] using hφ_adj (Fin.last (m + 1)))
    have hyStar_K : ∀ x : X, supportFun (evalPairing Y) K (-yStar) ≤
        (((2 : ℝ) * (φ (Fin.last (m + 1)) x + yStar (fderiv ℝ H xHat x)) : ℝ) : EReal) :=
      fun x ↦ (supportFun_le_iff (evalPairing Y)).2 fun k hk ↦ by
        have hkh : (-(1 / 2 : ℝ)) • k ∈ K_half := ⟨k, hk, rfl⟩
        have hle1 := (le_supportFun (evalPairing Y) hkh yStar).trans (hyStar_ineq x)
        rw [evalPairing_apply, map_smul, smul_eq_mul, EReal.coe_le_coe_iff] at hle1
        rw [evalPairing_apply, neg_apply, EReal.coe_le_coe_iff]
        linarith
    have hsup_WQ_ne_bot : supportFun (evalPairing X) W_Q xStar ≠ ⊥ := by
      obtain ⟨w₀, hw₀⟩ := hQ_ne
      exact fun hbot ↦
        EReal.coe_ne_bot _ (le_bot_iff.1 (hbot ▸ le_supportFun (evalPairing X) hw₀ xStar))
    have hsup_WQ_ne_top : supportFun (evalPairing X) W_Q xStar ≠ ⊤ := fun htop ↦
      EReal.coe_ne_top _ (top_le_iff.1 (htop ▸ htQ_ge))
    have hsup_K_ne_bot : supportFun (evalPairing Y) K (-yStar) ≠ ⊥ := by
      obtain ⟨k₀, hk₀⟩ := hK_ne
      exact fun hbot ↦
        EReal.coe_ne_bot _ (le_bot_iff.1 (hbot ▸ le_supportFun (evalPairing Y) hk₀ (-yStar)))
    have hsup_K_ne_top : supportFun (evalPairing Y) K (-yStar) ≠ ⊤ := fun htop ↦
      EReal.coe_ne_top _ (top_le_iff.1 (htop ▸ hyStar_K 0))
    set sQ : ℝ := (supportFun (evalPairing X) W_Q xStar).toReal
    set sK : ℝ := (supportFun (evalPairing Y) K (-yStar)).toReal
    have hsQ_coe : (sQ : EReal) = supportFun (evalPairing X) W_Q xStar :=
      EReal.coe_toReal hsup_WQ_ne_top hsup_WQ_ne_bot
    have hsK_coe : (sK : EReal) = supportFun (evalPairing Y) K (-yStar) :=
      EReal.coe_toReal hsup_K_ne_top hsup_K_ne_bot
    have htQ_ge_real : sQ ≤ tQ := EReal.coe_le_coe_iff.1 (hsQ_coe.symm ▸ htQ_ge)
    have hyStar_K_real : ∀ x : X,
        sK ≤ (2 : ℝ) * (φ (Fin.last (m + 1)) x + yStar (fderiv ℝ H xHat x)) :=
      fun x ↦ EReal.coe_le_coe_iff.1 (hsK_coe.symm ▸ hyStar_K x)
    have haff_sum_apply : ∀ (s : Finset (Fin m)) (ψ : Fin m → X →ᴬ[ℝ] ℝ) (x : X),
        (∑ j ∈ s, ψ j) x = ∑ j ∈ s, ψ j x := fun s ψ x ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousAffineMap.add_apply, ih]
    let Ltot : StrongDual ℝ X :=
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) + adjointCLM (fderiv ℝ H xHat) yStar + xStar
    have hmaster : ∀ x : X,
        0 ≤ (2 : ℝ) * Ltot x + ((∑ j : Fin m, μ j * S j) - (sK + 2 * sQ)) := fun x ↦ by
      have hsum_x : (∑ j : Fin m, φ j.castSucc.castSucc x) + φ (Fin.last m).castSucc x +
          φ (Fin.last (m + 1)) x = 0 := by
        have h0 : (∑ i : Fin (m + 2), φ i) x = 0 := by rw [hsum_zero]; rfl
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h0
        change (∑ j : Fin m, φ j.castSucc.castSucc) x + φ (Fin.last m).castSucc x +
          φ (Fin.last (m + 1)) x = 0 at h0
        rwa [haff_sum_apply] at h0
      have hsum_μ : 0 ≤ (∑ j : Fin m, φ j.castSucc.castSucc x) +
          ∑ j : Fin m, μ j * (gateauxDeriv ℝ (f j) xHat x + (1 / 2 : ℝ) * S j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_nonneg fun j _ ↦ hμ_ineq j x
      have hQ_x : φ (Fin.last m).castSucc x = -xStar x + tQ := by
        rw [hφQ_eq, mkContinuousAffine_apply]
      have hH_x := hyStar_K_real x
      have hL_eval : Ltot x =
          (∑ j : Fin m, μ j * gateauxDeriv ℝ (f j) xHat x) +
            yStar (fderiv ℝ H xHat x) + xStar x := by
        simp only [Ltot, add_apply, smul_apply,
          clm_fin_sum_apply, adjointCLM_apply_apply, smul_eq_mul]
      have hdistrib : (∑ j : Fin m, μ j * (gateauxDeriv ℝ (f j) xHat x + (1 / 2 : ℝ) * S j)) =
          (∑ j : Fin m, μ j * gateauxDeriv ℝ (f j) xHat x) +
            (1 / 2 : ℝ) * ∑ j : Fin m, μ j * S j := by
        calc (∑ j : Fin m, μ j * (gateauxDeriv ℝ (f j) xHat x + (1 / 2 : ℝ) * S j))
            = ∑ j : Fin m, (μ j * gateauxDeriv ℝ (f j) xHat x + (1 / 2 : ℝ) * (μ j * S j)) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ j : Fin m, μ j * gateauxDeriv ℝ (f j) xHat x) +
              (1 / 2 : ℝ) * ∑ j : Fin m, μ j * S j := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL_eval]; linarith
    have hLtot_zero : Ltot = 0 := by
      have h2 := eq_zero_of_forall_ge_neg (L := (2 : ℝ) • Ltot)
        (c := (∑ j : Fin m, μ j * S j) - (sK + 2 * sQ))
        (fun x ↦ by simpa [smul_eq_mul] using hmaster x)
      ext x
      have hx := congrArg (fun f : StrongDual ℝ X ↦ f x) h2
      rw [smul_apply, zero_apply, smul_eq_mul, mul_eq_zero] at hx
      exact hx.resolve_left (by norm_num)
    have hsec_real : sK + 2 * sQ ≤ ∑ j : Fin m, μ j * S j := by
      have h0 := hmaster 0
      rw [map_zero, mul_zero, zero_add, sub_nonneg] at h0
      exact h0
    have hsec_ereal : supportFun (evalPairing Y) K (-yStar) +
        (2 : EReal) * supportFun (evalPairing X) W_Q xStar ≤
        ((∑ j : Fin m, μ j * S j : ℝ) : EReal) := by
      rw [← hsK_coe, ← hsQ_coe]
      have h2_coe : ((2 : EReal) * (sQ : EReal)) = ((2 * sQ : ℝ) : EReal) := by norm_cast
      rw [h2_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hsec_real
    refine ⟨μ, xStar, yStar, hμ_nonneg, ?_, hxStar_cone, hxStar_d, hLtot_zero, hsec_ereal⟩
    by_contra hall_zero
    push Not at hall_zero
    rcases hall_zero with ⟨rfl, rfl, rfl⟩
    have hφj_nonneg : ∀ j : Fin m, ∀ x : X, 0 ≤ φ j.castSucc.castSucc x := fun j x ↦ by
      simpa using hμ_ineq j x
    have htQ_nonneg : 0 ≤ tQ := by
      have h0 := hφQ_adj (hQ_ne.some) hQ_ne.some_mem
      rw [mkContinuousAffine_apply, zero_apply, neg_zero, zero_add] at h0
      exact h0
    have hφQ_nonneg : ∀ x : X, 0 ≤ φ (Fin.last m).castSucc x := fun x ↦ by
      rw [hφQ_eq, mkContinuousAffine_apply]; simp [htQ_nonneg]
    have hφH_nonneg : ∀ x : X, 0 ≤ φ (Fin.last (m + 1)) x := fun x ↦ by
      have h0 := hyStar_K_real x
      have hsK0 : sK = 0 := by simp [sK, supportFun_zero_eq_zero hK_ne]
      rw [hsK0, zero_apply, add_zero] at h0
      linarith
    have hall_φ_zero : ∀ i : Fin (m + 2), ∀ x : X, φ i x = 0 := fun i x ↦ by
      have hsum_x : (∑ j : Fin m, φ j.castSucc.castSucc x) + φ (Fin.last m).castSucc x +
          φ (Fin.last (m + 1)) x = 0 := by
        have h0 : (∑ k : Fin (m + 2), φ k) x = 0 := by rw [hsum_zero]; rfl
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h0
        change (∑ j : Fin m, φ j.castSucc.castSucc) x + φ (Fin.last m).castSucc x +
          φ (Fin.last (m + 1)) x = 0 at h0
        rwa [haff_sum_apply] at h0
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i
      · linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hφj_nonneg j x,
          hφQ_nonneg x, hφH_nonneg x]
      · linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hφj_nonneg j x,
          hφQ_nonneg x, hφH_nonneg x]
      · have hsum_j_zero : ∑ k : Fin m, φ k.castSucc.castSucc x = 0 := by
          linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hφj_nonneg k x,
            hφQ_nonneg x, hφH_nonneg x]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hφj_nonneg k x).mp hsum_j_zero
          j (Finset.mem_univ j)
    exact hi₀_nonconst ⟨0, fun x ↦ hall_φ_zero i₀ x⟩

private theorem main_result_regular_of_descent {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {D Q : Set X} (hD : IsOpen D) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    {m : ℕ} {f : Fin m → X → ℝ} {H : X → Y} {xHat d : X}
    (hEff : Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D (fun x : X ↦ x) Q H)
      (fun x j ↦ f j x) xHat)
    (hH_strict : HasStrictFDerivAt H (fderiv ℝ H xHat) xHat)
    (hH_surj : Function.Surjective (fderiv ℝ H xHat))
    (hd : d ∈ criticalDirections f H (fun x : X ↦ x) Q xHat)
    (hReg : IsRegularDirection H (fun x : X ↦ x) Q xHat d)
    (hdesc : ∀ j : Fin m, linearizedDescentSet (f j) xHat d ⊆ secondOrderDescentVar D (f j) xHat d)
    {K : Set Y} (hK_conv : Convex ℝ K) (hK_sub : K ⊆ secondOrderWeakDirDeriv H xHat d) :
    ∃ (μ : Fin m → ℝ) (xStar : StrongDual ℝ X) (yStar : StrongDual ℝ Y),
      (∀ j, 0 ≤ μ j) ∧
      (μ ≠ 0 ∨ xStar ≠ 0 ∨ yStar ≠ 0) ∧
      xStar ∈ dualNormalCone Q xHat ∧
      xStar d = 0 ∧
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
        adjointCLM (fderiv ℝ H xHat) yStar + xStar = 0 ∧
      supportFun (evalPairing Y) K (-yStar) +
        (2 : EReal) * supportFun (evalPairing X) (secondOrderInteriorSet Q xHat d) xStar ≤
        ((∑ j : Fin m, μ j *
          sSup ((fun L : X →L[ℝ] ℝ ↦ L d) ''
            clarkeSecondOrderSubdiff (f j) xHat d) : ℝ) : EReal) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · obtain ⟨k₀, hk₀⟩ := (isRegularDirection_id_iff.mp hReg).1
    obtain ⟨μ, xStar, yStar, hμ, hne, hxStar, hd0, hfo, hsec⟩ :=
      main_result_regular_nonempty_of_descent hD hQ_conv hQ_int hEff hH_strict hH_surj hd hReg
        hdesc (convex_singleton k₀) (Set.singleton_nonempty k₀) (Set.singleton_subset_iff.mpr hk₀)
    refine ⟨μ, xStar, yStar, hμ, hne, hxStar, hd0, hfo, ?_⟩
    rw [supportFun_empty, EReal.bot_add]
    exact bot_le
  · exact main_result_regular_nonempty_of_descent hD hQ_conv hQ_int hEff hH_strict hH_surj hd hReg
      hdesc hK_conv hK_ne hK_sub

private theorem main_result_of_descent {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {D Q : Set X} (hD : IsOpen D) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    {m : ℕ} {f : Fin m → X → ℝ} {H : X → Y} {xHat d : X}
    (hEff : Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D (fun x : X ↦ x) Q H)
      (fun x j ↦ f j x) xHat)
    (hH_strict : HasStrictFDerivAt H (fderiv ℝ H xHat) xHat)
    (hH_surj : Function.Surjective (fderiv ℝ H xHat))
    (hd : d ∈ criticalDirections f H (fun x : X ↦ x) Q xHat)
    (hdesc : ∀ j : Fin m, linearizedDescentSet (f j) xHat d ⊆ secondOrderDescentVar D (f j) xHat d)
    (hdesc0 : ∀ j : Fin m, linearizedDescentSet (f j) xHat 0 ⊆ secondOrderDescentVar D (f j) xHat 0)
    {K : Set Y} (hK_conv : Convex ℝ K) (hK_sub : K ⊆ secondOrderWeakDirDeriv H xHat d) :
    ∃ (μ : Fin m → ℝ) (xStar : StrongDual ℝ X) (yStar : StrongDual ℝ Y),
      (∀ j, 0 ≤ μ j) ∧
      (μ ≠ 0 ∨ xStar ≠ 0 ∨ yStar ≠ 0) ∧
      xStar ∈ dualNormalCone Q xHat ∧
      xStar d = 0 ∧
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
        adjointCLM (fderiv ℝ H xHat) yStar + xStar = 0 ∧
      supportFun (evalPairing Y) K (-yStar) +
        (2 : EReal) * supportFun (evalPairing X) (secondOrderInteriorSet Q xHat d) xStar ≤
        ((∑ j : Fin m, μ j *
          sSup ((fun L : X →L[ℝ] ℝ ↦ L d) ''
            clarkeSecondOrderSubdiff (f j) xHat d) : ℝ) : EReal) := by
  by_cases hReg : IsRegularDirection H (fun x : X ↦ x) Q xHat d
  · exact main_result_regular_of_descent hD hQ_conv hQ_int hEff hH_strict hH_surj hd hReg
      hdesc hK_conv hK_sub
  · have hxQ : xHat ∈ Q := (mem_constrainedFeasibleSet_iff.mp hEff.mem).2.1
    obtain ⟨μ, xStar, yStar, hμ, hne, hxStar, _, hfo, _⟩ :=
      main_result_regular_of_descent hD hQ_conv hQ_int hEff hH_strict hH_surj
        (zero_mem_criticalDirections hxQ) (isRegularDirection_zero hQ_conv hQ_int hxQ) hdesc0
        (convex_singleton (0 : Y))
        (Set.singleton_subset_iff.mpr (zero_mem_secondOrderWeakDirDeriv_zero_aux H xHat))
    have hd_crit := mem_criticalDirections_id_iff.mp hd
    have hxd_ge : 0 ≤ xStar d := by
      have h0 := congrArg (fun φ : StrongDual ℝ X ↦ φ d) hfo
      simp only [add_apply, zero_apply, smul_apply, clm_fin_sum_apply, adjointCLM_apply_apply,
        hd_crit.2.1, map_zero, add_zero, smul_eq_mul] at h0
      have hsum_nonpos : ∑ j : Fin m, μ j * gateauxDeriv ℝ (f j) xHat d ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hμ j) (hd_crit.1 j)
      linarith
    have hxd_le : xStar d ≤ 0 := by
      refine closure_minimal (fun v hv ↦ ?_) (isClosed_Iic.preimage xStar.continuous) hd_crit.2.2
      simp only [mem_posCone_iff, Set.sub_singleton, Set.mem_image] at hv
      rcases hv with ⟨t, ht, _, ⟨q, hq, rfl⟩, rfl⟩
      change xStar (t • (q - xHat)) ≤ 0
      rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le ((mem_dualNormalCone_iff.1 hxStar).2 q hq)
    refine ⟨μ, xStar, yStar, hμ, hne, hxStar, le_antisymm hxd_le hxd_ge, hfo, ?_⟩
    rw [isRegularDirection_id_iff, not_and_or] at hReg
    rcases hReg with hH_emp | hQ_emp
    · rw [Set.not_nonempty_iff_eq_empty] at hH_emp
      have hK_emp : K = ∅ := Set.eq_empty_of_subset hK_sub hH_emp
      rw [hK_emp, supportFun_empty, EReal.bot_add]
      exact bot_le
    · rw [Set.not_nonempty_iff_eq_empty] at hQ_emp
      rw [hQ_emp, supportFun_empty, EReal.mul_bot_of_pos (by norm_num : (0 : EReal) < 2),
        EReal.add_bot]
      exact bot_le

end CoreOptimality

/-! ### Part 3: Main Optimality Theorems for `(P₁)` and `(P)` (Theorems 3.4 and 3.3) -/

section MainTheorems

/-- **Theorem 3.4** (`main.tex`, lines 636–762) for problem `(P₁)` (`G = id`): second-order
necessary optimality conditions at a weak Pareto efficient solution `xHat` along any critical
direction `d` and convex subset `K ⊆ secondOrderWeakDirDeriv H xHat d` when `fderiv ℝ H xHat` is
surjective. -/
theorem main_result {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hBX : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
    {D Q : Set X} (hD : IsOpen D) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    {m : ℕ} {f : Fin m → X → ℝ} (hf : ∀ j : Fin m, IsGateauxC11On D (f j))
    {H : X → Y} {xHat d : X}
    (hEff : Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D (fun x : X ↦ x) Q H)
      (fun x j ↦ f j x) xHat)
    (hH_strict : HasStrictFDerivAt H (fderiv ℝ H xHat) xHat)
    (hH_surj : Function.Surjective (fderiv ℝ H xHat))
    (hd : d ∈ criticalDirections f H (fun x : X ↦ x) Q xHat)
    {K : Set Y} (hK_conv : Convex ℝ K) (hK_sub : K ⊆ secondOrderWeakDirDeriv H xHat d) :
    ∃ (μ : Fin m → ℝ) (xStar : StrongDual ℝ X) (yStar : StrongDual ℝ Y),
      (∀ j, 0 ≤ μ j) ∧
      (μ ≠ 0 ∨ xStar ≠ 0 ∨ yStar ≠ 0) ∧
      xStar ∈ dualNormalCone Q xHat ∧
      xStar d = 0 ∧
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
        adjointCLM (fderiv ℝ H xHat) yStar + xStar = 0 ∧
      supportFun (evalPairing Y) K (-yStar) +
        (2 : EReal) * supportFun (evalPairing X) (secondOrderInteriorSet Q xHat d) xStar ≤
        ((∑ j : Fin m, μ j *
          sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff (f j) xHat d) : ℝ) : EReal) :=
  have hxD : xHat ∈ D := (mem_constrainedFeasibleSet_iff.mp hEff.mem).1
  have hd_crit := mem_criticalDirections_id_iff.mp hd
  main_result_of_descent hD hQ_conv hQ_int hEff hH_strict hH_surj hd
    (fun j ↦ linearizedDescentSet_subset_secondOrderDescentVar hBX hD (hf j) hxD (hd_crit.1 j))
    (fun j ↦ linearizedDescentSet_subset_secondOrderDescentVar hBX hD (hf j) hxD (by simp))
    hK_conv hK_sub

/-- Singleton specialization of **Theorem 3.4** (`main.tex`, lines 636–762) for `K = {k₀}`: holds
assuming only that `Set.range (fderiv ℝ H xHat)` is closed (without surjectivity of
`fderiv ℝ H xHat`), by Hahn–Banach separation on `Set.range (fderiv ℝ H xHat)` in Case 2. -/
theorem main_result_singleton {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hBX : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
    {D Q : Set X} (hD : IsOpen D) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    {m : ℕ} {f : Fin m → X → ℝ} (hf : ∀ j : Fin m, IsGateauxC11On D (f j))
    {H : X → Y} {xHat d : X}
    (hEff : Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D (fun x : X ↦ x) Q H)
      (fun x j ↦ f j x) xHat)
    (hH_strict : HasStrictFDerivAt H (fderiv ℝ H xHat) xHat)
    (hH_range : IsClosed (Set.range (fderiv ℝ H xHat)))
    (hd : d ∈ criticalDirections f H (fun x : X ↦ x) Q xHat)
    {k₀ : Y} (hk₀ : k₀ ∈ secondOrderWeakDirDeriv H xHat d) :
    ∃ (μ : Fin m → ℝ) (xStar : StrongDual ℝ X) (yStar : StrongDual ℝ Y),
      (∀ j, 0 ≤ μ j) ∧
      (μ ≠ 0 ∨ xStar ≠ 0 ∨ yStar ≠ 0) ∧
      xStar ∈ dualNormalCone Q xHat ∧
      xStar d = 0 ∧
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
        adjointCLM (fderiv ℝ H xHat) yStar + xStar = 0 ∧
      supportFun (evalPairing Y) ({k₀} : Set Y) (-yStar) +
        (2 : EReal) * supportFun (evalPairing X) (secondOrderInteriorSet Q xHat d) xStar ≤
        ((∑ j : Fin m, μ j *
          sSup ((fun L : X →L[ℝ] ℝ ↦ L d) ''
            clarkeSecondOrderSubdiff (f j) xHat d) : ℝ) : EReal) := by
  by_cases hsurj : Function.Surjective (fderiv ℝ H xHat)
  · exact main_result hBX hD hQ_conv hQ_int hf hEff hH_strict hsurj hd
      (convex_singleton k₀) (Set.singleton_subset_iff.mpr hk₀)
  · obtain ⟨y₀, hy₀_ne, hy₀_adj⟩ :=
      exists_dual_eq_zero_on_range_of_not_surjective hH_range hsurj
    have hxQ : xHat ∈ Q := (mem_constrainedFeasibleSet_iff.mp hEff.mem).2.1
    let yStar : StrongDual ℝ Y := if 0 ≤ y₀ k₀ then y₀ else -y₀
    have hyStar_ne : yStar ≠ 0 := by
      dsimp [yStar]; split_ifs <;> simp [hy₀_ne]
    have hyStar_adj : adjointCLM (fderiv ℝ H xHat) yStar = 0 := by
      dsimp [yStar]; split_ifs
      · exact hy₀_adj
      · ext x
        have hx0 : y₀ (fderiv ℝ H xHat x) = 0 := by
          rw [← adjointCLM_apply_apply]; exact ContinuousLinearMap.ext_iff.mp hy₀_adj x
        change -y₀ (fderiv ℝ H xHat x) = 0
        rw [hx0, neg_zero]
    have hyStar_k₀ : (-yStar) k₀ ≤ 0 := by
      dsimp [yStar]; split_ifs with hpos
      · simp [hpos]
      · push Not at hpos; simp [hpos.le]
    refine ⟨0, 0, yStar, fun _ ↦ le_rfl, Or.inr (Or.inr hyStar_ne),
      zero_mem_dualNormalCone hxQ, by simp, ?_, ?_⟩
    · simp [hyStar_adj]
    · rw [supportFun_evalPairing_singleton, neg_apply]
      have hQ_le : supportFun (evalPairing X) (secondOrderInteriorSet Q xHat d)
          (0 : StrongDual ℝ X) ≤ 0 := supportFun_zero_nonpos _
      have h2Q : (2 : EReal) * supportFun (evalPairing X) (secondOrderInteriorSet Q xHat d)
          (0 : StrongDual ℝ X) ≤ 0 := by
        calc (2 : EReal) * supportFun (evalPairing X) (secondOrderInteriorSet Q xHat d)
              (0 : StrongDual ℝ X) ≤ (2 : EReal) * 0 :=
              mul_le_mul_of_nonneg_left hQ_le (by norm_num)
          _ = 0 := by simp
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, EReal.coe_zero]
      calc (((-yStar k₀ : ℝ)) : EReal) +
            (2 : EReal) * supportFun (evalPairing X) (secondOrderInteriorSet Q xHat d)
              (0 : StrongDual ℝ X)
          ≤ (0 : EReal) + 0 := add_le_add (EReal.coe_nonpos.2 hyStar_k₀) h2Q
        _ = 0 := by simp

private lemma gateauxDeriv_fst_eq {X Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : X → ℝ} {x : X} (hg : GateauxDifferentiableAt ℝ g x) (z : Z) (p : X × Z) :
    gateauxDeriv ℝ (fun q : X × Z ↦ g q.1) (x, z) p = gateauxDeriv ℝ g x p.1 := by
  have hhas : HasGateauxDerivAt (fun q : X × Z ↦ g q.1)
      ((gateauxDeriv ℝ g x).comp (ContinuousLinearMap.fst ℝ X Z)) (x, z) := fun v ↦
    hg.hasGateauxDerivAt v.1
  rw [hhas.gateauxDeriv]; rfl

private lemma isGateauxC11On_fst {X Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set X} {g : X → ℝ} (hg : IsGateauxC11On D g) :
    IsGateauxC11On (D ×ˢ (Set.univ : Set Z)) (fun q : X × Z ↦ g q.1) := by
  refine ⟨fun q hq ↦ ⟨(gateauxDeriv ℝ g q.1).comp (ContinuousLinearMap.fst ℝ X Z), fun v ↦
    (hg.1 q.1 hq.1).hasGateauxDerivAt v.1⟩, fun q hq ↦ ?_⟩
  obtain ⟨K, U, hU, hlip⟩ := hg.2 hq.1
  have hU' : (U ×ˢ (Set.univ : Set Z)) ∈ 𝓝[D ×ˢ (Set.univ : Set Z)] q := by
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod hU univ_mem
  refine ⟨K, (U ×ˢ Set.univ) ∩ (D ×ˢ Set.univ), inter_mem hU' self_mem_nhdsWithin,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hdist : dist (gateauxDeriv ℝ g a.1) (gateauxDeriv ℝ g b.1) ≤ (K : ℝ) * dist a.1 b.1 :=
    hlip.dist_le_mul a.1 ha.1.1 b.1 hb.1.1
  simp only [dist_eq_norm] at hdist ⊢
  have hop : ‖gateauxDeriv ℝ (fun p : X × Z ↦ g p.1) a -
      gateauxDeriv ℝ (fun p : X × Z ↦ g p.1) b‖ ≤
      ‖gateauxDeriv ℝ g a.1 - gateauxDeriv ℝ g b.1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simp only [sub_apply,
      gateauxDeriv_fst_eq (hg.1 a.1 ha.2.1) a.2 v,
      gateauxDeriv_fst_eq (hg.1 b.1 hb.2.1) b.2 v]
    exact ((gateauxDeriv ℝ g a.1 - gateauxDeriv ℝ g b.1).le_opNorm v.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
  exact hop.trans (hdist.trans (mul_le_mul_of_nonneg_left (norm_fst_le (a - b)) K.coe_nonneg))

private lemma clarkeSecondOrderSubdiff_fst_subset {X Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set X} (hD : IsOpen D) {g : X → ℝ} (hg : IsGateauxC11On D g) {x : X} (hx : x ∈ D)
    (z : Z) (dx : X) (dz : Z) :
    clarkeSecondOrderSubdiff (fun q : X × Z ↦ g q.1) (x, z) (dx, dz) ⊆
      (fun L : X →L[ℝ] ℝ ↦ L.comp (ContinuousLinearMap.fst ℝ X Z)) ''
        clarkeSecondOrderSubdiff g x dx := by
  intro M hM
  have heq_nhds : (fun q : X × Z ↦ gateauxDeriv ℝ (fun p : X × Z ↦ g p.1) q (dx, dz)) =ᶠ[𝓝 (x, z)]
      fun q : X × Z ↦ gateauxDeriv ℝ g q.1 dx := by
    filter_upwards [(hD.prod isOpen_univ).mem_nhds (⟨hx, Set.mem_univ z⟩ : (x, z) ∈ D ×ˢ univ)]
      with q hq
    exact gateauxDeriv_fst_eq (hg.1 q.1 hq.1) q.2 (dx, dz)
  rw [clarkeSecondOrderSubdiff_def, clarkeSubdiff_congr_nhds_aux heq_nhds] at hM
  have hM_snd : ∀ w : Z, M (0, w) = 0 := fun w ↦ by
    have hdir : clarkeDirDeriv (fun q : X × Z ↦ gateauxDeriv ℝ g q.1 dx) (x, z) (0, w) = 0 := by
      rw [clarkeDirDeriv_def]
      have hconst : (fun p : (X × Z) × ℝ ↦
          (((gateauxDeriv ℝ g (p.1 + p.2 • (0, w)).1 dx - gateauxDeriv ℝ g p.1.1 dx) / p.2 : ℝ) :
            EReal)) = fun _ ↦ (0 : EReal) := by
        ext p
        simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, sub_self, zero_div,
          EReal.coe_zero]
      rw [hconst, Filter.limsup_const]
    have hdir2 :
        clarkeDirDeriv (fun q : X × Z ↦ gateauxDeriv ℝ g q.1 dx) (x, z) (0, -w) = 0 := by
      rw [clarkeDirDeriv_def]
      have hconst : (fun p : (X × Z) × ℝ ↦
          (((gateauxDeriv ℝ g (p.1 + p.2 • (0, -w)).1 dx - gateauxDeriv ℝ g p.1.1 dx) / p.2 : ℝ) :
            EReal)) = fun _ ↦ (0 : EReal) := by
        ext p
        simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, sub_self, zero_div,
          EReal.coe_zero]
      rw [hconst, Filter.limsup_const]
    have hle1 : M (0, w) ≤ 0 := by
      have h := (mem_clarkeSubdiff_iff.1 hM (0, w)).trans_eq hdir
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h
      exact h
    have hle2 : M (0, -w) ≤ 0 := by
      have h := (mem_clarkeSubdiff_iff.1 hM (0, -w)).trans_eq hdir2
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h
      exact h
    rw [show ((0 : X), -w) = -((0 : X), w) by ext <;> simp, map_neg] at hle2
    linarith
  refine ⟨M.comp (ContinuousLinearMap.inl ℝ X Z), ?_, ContinuousLinearMap.ext fun ⟨u, w⟩ ↦ ?_⟩
  · rw [clarkeSecondOrderSubdiff_def, mem_clarkeSubdiff_iff]; intro v
    have hv := mem_clarkeSubdiff_iff.1 hM (v, 0)
    have hdir_le : clarkeDirDeriv (fun q : X × Z ↦ gateauxDeriv ℝ g q.1 dx) (x, z) (v, 0) ≤
        clarkeDirDeriv (fun y : X ↦ gateauxDeriv ℝ g y dx) x v := by
      rw [clarkeDirDeriv_def, clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
      refine sInf_le_sInf fun a ha ↦ ?_
      have htend : Tendsto (fun p : (X × Z) × ℝ ↦ (p.1.1, p.2))
          (𝓝 (x, z) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
        (continuous_fst.continuousAt.tendsto.comp tendsto_fst).prodMk tendsto_snd
      exact (htend.eventually ha).mono fun p hp ↦ by simpa using hp
    exact hv.trans hdir_le
  · have hdecomp : (u, w) = ((u, 0) : X × Z) + (0, w) := by ext <;> simp
    change M (u, 0) = M (u, w)
    rw [hdecomp, map_add, hM_snd w, add_zero]

private lemma sSup_clarkeSecondOrderSubdiff_fst_le {X Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set X} (hD : IsOpen D) {g : X → ℝ} (hg : IsGateauxC11On D g) {x : X} (hx : x ∈ D)
    (z : Z) (dx : X) (dz : Z) :
    sSup ((fun M : (X × Z) →L[ℝ] ℝ ↦ M (dx, dz)) ''
        clarkeSecondOrderSubdiff (fun q : X × Z ↦ g q.1) (x, z) (dx, dz)) ≤
      sSup ((fun L : X →L[ℝ] ℝ ↦ L dx) '' clarkeSecondOrderSubdiff g x dx) := by
  have hne : ((fun M : (X × Z) →L[ℝ] ℝ ↦ M (dx, dz)) ''
      clarkeSecondOrderSubdiff (fun q : X × Z ↦ g q.1) (x, z) (dx, dz)).Nonempty :=
    ((nonempty_clarkeSecondOrderSubdiff (hD.prod isOpen_univ) (isGateauxC11On_fst hg)
      ⟨hx, Set.mem_univ z⟩ (dx, dz))).image _
  refine csSup_le hne ?_
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨L, hL, rfl⟩ := clarkeSecondOrderSubdiff_fst_subset hD hg hx z dx dz hM
  exact le_csSup (bddAbove_image_clarkeSecondOrderSubdiff_apply hD hg hx dx dx) ⟨L, hL, rfl⟩

private lemma le_sSup_clarkeSecondOrderSubdiff_fst {X Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set X} (hD : IsOpen D) {g : X → ℝ} (hg : IsGateauxC11On D g) {x : X} (hx : x ∈ D)
    (z : Z) (dx : X) (dz : Z) :
    sSup ((fun L : X →L[ℝ] ℝ ↦ L dx) '' clarkeSecondOrderSubdiff g x dx) ≤
      sSup ((fun M : (X × Z) →L[ℝ] ℝ ↦ M (dx, dz)) ''
        clarkeSecondOrderSubdiff (fun q : X × Z ↦ g q.1) (x, z) (dx, dz)) := by
  have hne : ((fun L : X →L[ℝ] ℝ ↦ L dx) '' clarkeSecondOrderSubdiff g x dx).Nonempty :=
    (nonempty_clarkeSecondOrderSubdiff hD hg hx dx).image _
  refine csSup_le hne ?_
  rintro _ ⟨L, hL, rfl⟩
  have hcomp_mem : L.comp (ContinuousLinearMap.fst ℝ X Z) ∈
      clarkeSecondOrderSubdiff (fun q : X × Z ↦ g q.1) (x, z) (dx, dz) := by
    have heq_nhds :
        (fun q : X × Z ↦ gateauxDeriv ℝ (fun p : X × Z ↦ g p.1) q (dx, dz)) =ᶠ[𝓝 (x, z)]
          fun q : X × Z ↦ gateauxDeriv ℝ g q.1 dx := by
      filter_upwards [(hD.prod isOpen_univ).mem_nhds (⟨hx, Set.mem_univ z⟩ : (x, z) ∈ D ×ˢ univ)]
        with q hq
      exact gateauxDeriv_fst_eq (hg.1 q.1 hq.1) q.2 (dx, dz)
    rw [clarkeSecondOrderSubdiff_def, clarkeSubdiff_congr_nhds_aux heq_nhds,
      mem_clarkeSubdiff_iff]
    intro v
    have hv := mem_clarkeSubdiff_iff.1 hL v.1
    have hdir_le : clarkeDirDeriv (fun y : X ↦ gateauxDeriv ℝ g y dx) x v.1 ≤
        clarkeDirDeriv (fun q : X × Z ↦ gateauxDeriv ℝ g q.1 dx) (x, z) v := by
      rw [clarkeDirDeriv_def, clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
      refine sInf_le_sInf fun a ha ↦ ?_
      have htend : Tendsto (fun p : X × ℝ ↦ ((p.1, z), p.2))
          (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, z) ×ˢ 𝓝[>] (0 : ℝ)) :=
        ((Tendsto.prodMk_nhds tendsto_id tendsto_const_nhds).comp tendsto_fst).prodMk tendsto_snd
      exact (htend.eventually ha).mono fun p hp ↦ by simpa using hp
    exact hv.trans hdir_le
  exact le_csSup (bddAbove_image_clarkeSecondOrderSubdiff_apply (hD.prod isOpen_univ)
    (isGateauxC11On_fst hg) ⟨hx, Set.mem_univ z⟩ (dx, dz) (dx, dz))
    ⟨L.comp (ContinuousLinearMap.fst ℝ X Z), hcomp_mem, rfl⟩

private lemma linearizedDescentSet_fst_subset_secondOrderDescentVar {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hBX : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
    {D : Set X} (hD : IsOpen D) {g : X → ℝ} (hg : IsGateauxC11On D g) {x : X} (hx : x ∈ D)
    (z : Z) {dx : X} (dz : Z) (hdx : gateauxDeriv ℝ g x dx ≤ 0) :
    linearizedDescentSet (fun q : X × Z ↦ g q.1) (x, z) (dx, dz) ⊆
      secondOrderDescentVar (D ×ˢ (Set.univ : Set Z)) (fun q : X × Z ↦ g q.1) (x, z) (dx, dz) := by
  intro ⟨wx, wz⟩ hw
  rw [mem_linearizedDescentSet_iff, gateauxDeriv_fst_eq (hg.1 x hx) z (wx, wz)] at hw
  dsimp only at hw
  have hsub_sup :
      sSup ((fun L : X →L[ℝ] ℝ ↦ L dx) '' clarkeSecondOrderSubdiff g x dx) ≤
      sSup ((fun L : (X × Z) →L[ℝ] ℝ ↦ L (dx, dz)) ''
        clarkeSecondOrderSubdiff (fun q : X × Z ↦ g q.1) (x, z) (dx, dz)) :=
    le_sSup_clarkeSecondOrderSubdiff_fst hD hg hx z dx dz
  have hsub_half := mul_le_mul_of_nonneg_left hsub_sup (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hwx_mem : wx ∈ linearizedDescentSet g x dx := by
    rw [mem_linearizedDescentSet_iff]
    exact (add_le_add_right hsub_half (gateauxDeriv ℝ g x wx)).trans_lt hw
  obtain ⟨εBar, hεBar, hmem⟩ :=
    mem_secondOrderDescentVar_iff.mp
      (linearizedDescentSet_subset_secondOrderDescentVar hBX hD hg hx hdx hwx_mem)
  refine mem_secondOrderDescentVar_iff.mpr ⟨εBar, hεBar, fun ε hε w hw' ↦ ?_⟩
  have h1 := hmem ε hε w.1 ((norm_fst_le w).trans_lt hw')
  exact ⟨⟨h1.1, Set.mem_univ _⟩, h1.2⟩

private lemma supportFun_prod_le {Y Z : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set Y) (M : Set Z) (yzStar : StrongDual ℝ (Y × Z)) :
    supportFun (evalPairing Y) K (-(yzStar.comp (ContinuousLinearMap.inl ℝ Y Z))) +
      supportFun (evalPairing Z) M (-(yzStar.comp (ContinuousLinearMap.inr ℝ Y Z))) ≤
      supportFun (evalPairing (Y × Z)) (K ×ˢ M) (-yzStar) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · rw [supportFun_empty, EReal.bot_add]; exact bot_le
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · rw [supportFun_empty, EReal.add_bot]; exact bot_le
  by_cases htop : supportFun (evalPairing (Y × Z)) (K ×ˢ M) (-yzStar) = ⊤
  · rw [htop]; exact le_top
  rcases hK_ne with ⟨k₀, hk₀⟩
  rcases hM_ne with ⟨m₀, hm₀⟩
  have hbot : supportFun (evalPairing (Y × Z)) (K ×ˢ M) (-yzStar) ≠ ⊥ := fun hb ↦
    EReal.coe_ne_bot _ (le_bot_iff.1 (hb ▸ le_supportFun (evalPairing (Y × Z))
      (Set.mk_mem_prod hk₀ hm₀) (-yzStar)))
  set S_KM : ℝ := (supportFun (evalPairing (Y × Z)) (K ×ˢ M) (-yzStar)).toReal
  have hS_KM : (S_KM : EReal) = supportFun (evalPairing (Y × Z)) (K ×ˢ M) (-yzStar) :=
    EReal.coe_toReal htop hbot
  have hpair_le : ∀ k ∈ K, ∀ m ∈ M,
      (-(yzStar.comp (ContinuousLinearMap.inl ℝ Y Z))) k +
        (-(yzStar.comp (ContinuousLinearMap.inr ℝ Y Z))) m ≤ S_KM := fun k hk m hm ↦ by
    have hle := (le_supportFun (evalPairing (Y × Z)) (Set.mk_mem_prod hk hm) (-yzStar)).trans_eq
      hS_KM.symm
    rw [evalPairing_apply, neg_apply, EReal.coe_le_coe_iff] at hle
    have hsplit : yzStar (k, m) =
        (yzStar.comp (ContinuousLinearMap.inl ℝ Y Z)) k +
          (yzStar.comp (ContinuousLinearMap.inr ℝ Y Z)) m := by
      have hvec : (k, m) = ContinuousLinearMap.inl ℝ Y Z k + ContinuousLinearMap.inr ℝ Y Z m := by
        ext <;> simp
      rw [hvec, map_add]; rfl
    simp only [neg_apply]; linarith
  have hbdd_K : BddAbove ((fun k : Y ↦ (-(yzStar.comp (ContinuousLinearMap.inl ℝ Y Z))) k) '' K) :=
    ⟨S_KM - (-(yzStar.comp (ContinuousLinearMap.inr ℝ Y Z))) m₀, by
      rintro _ ⟨k, hk, rfl⟩; linarith [hpair_le k hk m₀ hm₀]⟩
  have hbdd_M : BddAbove ((fun m : Z ↦ (-(yzStar.comp (ContinuousLinearMap.inr ℝ Y Z))) m) '' M) :=
    ⟨S_KM - (-(yzStar.comp (ContinuousLinearMap.inl ℝ Y Z))) k₀, by
      rintro _ ⟨m, hm, rfl⟩; linarith [hpair_le k₀ hk₀ m hm]⟩
  rw [supportFun_evalPairing_eq_sSup_of_bddAbove ⟨k₀, hk₀⟩ hbdd_K,
    supportFun_evalPairing_eq_sSup_of_bddAbove ⟨m₀, hm₀⟩ hbdd_M, ← hS_KM, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hstep1 : ∀ k ∈ K,
      (-(yzStar.comp (ContinuousLinearMap.inl ℝ Y Z))) k +
        sSup ((fun m : Z ↦ (-(yzStar.comp (ContinuousLinearMap.inr ℝ Y Z))) m) '' M) ≤ S_KM :=
    fun k hk ↦ by
      have hsM : sSup ((fun m : Z ↦ (-(yzStar.comp (ContinuousLinearMap.inr ℝ Y Z))) m) '' M) ≤
          S_KM - (-(yzStar.comp (ContinuousLinearMap.inl ℝ Y Z))) k :=
        csSup_le (Set.Nonempty.image _ ⟨m₀, hm₀⟩)
          (by rintro _ ⟨m, hm, rfl⟩; linarith [hpair_le k hk m hm])
      linarith
  have hsK : sSup ((fun k : Y ↦ (-(yzStar.comp (ContinuousLinearMap.inl ℝ Y Z))) k) '' K) ≤
      S_KM - sSup ((fun m : Z ↦ (-(yzStar.comp (ContinuousLinearMap.inr ℝ Y Z))) m) '' M) :=
    csSup_le (Set.Nonempty.image _ ⟨k₀, hk₀⟩)
      (by rintro _ ⟨k, hk, rfl⟩; linarith [hstep1 k hk])
  linarith

private lemma supportFun_univ_prod_eq {X Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (W : Set Z) {pStar : StrongDual ℝ (X × Z)} {zStar : StrongDual ℝ Z}
    (hpStar : ∀ u : X, ∀ v : Z, pStar (u, v) = zStar v) :
    supportFun (evalPairing (X × Z)) ((Set.univ : Set X) ×ˢ W) pStar =
      supportFun (evalPairing Z) W zStar := by
  refine le_antisymm ((supportFun_le_iff (evalPairing (X × Z))).2 ?_)
    ((supportFun_le_iff (evalPairing Z)).2 ?_)
  · rintro ⟨u, v⟩ ⟨_, hv⟩
    rw [evalPairing_apply, hpStar u v]
    simpa [evalPairing_apply] using le_supportFun (evalPairing Z) hv zStar
  · intro v hv
    have hle := le_supportFun (evalPairing (X × Z))
      (Set.mk_mem_prod (Set.mem_univ (0 : X)) hv) pStar
    rwa [evalPairing_apply, hpStar 0 v] at hle

/-- **Theorem 3.3** (`main.tex`, lines 611–634, 765–777) for problem `(P)`: second-order necessary
optimality conditions at a weak Pareto efficient solution `xHat` along any critical direction `d`
and convex sets `K ⊆ secondOrderWeakDirDeriv H xHat d`, `M ⊆ secondOrderWeakDirDeriv G xHat d` with
`K ×ˢ M ⊆ secondOrderWeakDirDeriv (fun p : X × Z ↦ (H p.1, G p.1 - p.2)) (xHat, G xHat)
(d, fderiv ℝ G xHat d)` when `fderiv ℝ H xHat` is surjective. -/
theorem main_result_1 {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hBX : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
    {D : Set X} (hD : IsOpen D) {Q : Set Z} (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    {m : ℕ} {f : Fin m → X → ℝ} (hf : ∀ j : Fin m, IsGateauxC11On D (f j))
    {H : X → Y} {G : X → Z} {xHat d : X}
    (hEff : Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D G Q H)
      (fun x j ↦ f j x) xHat)
    (hH_strict : HasStrictFDerivAt H (fderiv ℝ H xHat) xHat)
    (hG_strict : HasStrictFDerivAt G (fderiv ℝ G xHat) xHat)
    (hH_surj : Function.Surjective (fderiv ℝ H xHat))
    (hd : d ∈ criticalDirections f H G Q xHat)
    {K : Set Y} {M : Set Z} (hK_conv : Convex ℝ K) (hM_conv : Convex ℝ M)
    (hKM_sub : K ×ˢ M ⊆
      secondOrderWeakDirDeriv (fun p : X × Z ↦ (H p.1, G p.1 - p.2)) (xHat, G xHat)
        (d, fderiv ℝ G xHat d)) :
    ∃ (μ : Fin m → ℝ) (yStar : StrongDual ℝ Y) (zStar : StrongDual ℝ Z),
      (∀ j, 0 ≤ μ j) ∧
      (μ ≠ 0 ∨ yStar ≠ 0 ∨ zStar ≠ 0) ∧
      zStar ∈ dualNormalCone Q (G xHat) ∧
      zStar (fderiv ℝ G xHat d) = 0 ∧
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
        adjointCLM (fderiv ℝ H xHat) yStar + adjointCLM (fderiv ℝ G xHat) zStar = 0 ∧
      supportFun (evalPairing Y) K (-yStar) +
        supportFun (evalPairing Z) M (-zStar) +
        (2 : EReal) * supportFun (evalPairing Z)
          (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)) zStar ≤
        ((∑ j : Fin m, μ j *
          sSup ((fun L : X →L[ℝ] ℝ ↦ L d) ''
            clarkeSecondOrderSubdiff (f j) xHat d) : ℝ) : EReal) := by
  let D_t : Set (X × Z) := D ×ˢ Set.univ
  let Q_t : Set (X × Z) := Set.univ ×ˢ Q
  let f_t : Fin m → (X × Z) → ℝ := fun j p ↦ f j p.1
  let H_t : (X × Z) → (Y × Z) := fun p ↦ (H p.1, G p.1 - p.2)
  let pHat : X × Z := (xHat, G xHat)
  let d_t : X × Z := (d, fderiv ℝ G xHat d)
  have hx_feas := hEff.mem
  have hxD : xHat ∈ D := (mem_constrainedFeasibleSet_iff.mp hx_feas).1
  have hxQ : G xHat ∈ Q := (mem_constrainedFeasibleSet_iff.mp hx_feas).2.1
  have hxH : H xHat = 0 := (mem_constrainedFeasibleSet_iff.mp hx_feas).2.2
  have hQ_t_int : (interior Q_t).Nonempty := by
    rw [interior_prod_eq, isOpen_univ.interior_eq]
    exact Set.univ_nonempty.prod hQ_int
  have hEff_t : Multiobjective.IsWeaklyEfficient
      (constrainedFeasibleSet D_t (fun p : X × Z ↦ p) Q_t H_t) (fun p j ↦ f_t j p) pHat := by
    rw [Multiobjective.isWeaklyEfficient_iff]
    refine ⟨⟨⟨hxD, Set.mem_univ _⟩, ⟨Set.mem_univ _, hxQ⟩, by simp [H_t, pHat, hxH]⟩, ?_⟩
    rintro ⟨x, z⟩ ⟨⟨hxD', _⟩, ⟨_, hzQ'⟩, hHz⟩ hdom
    have hGz : G x = z := sub_eq_zero.mp (Prod.mk.inj hHz).2
    have hHx : H x = 0 := (Prod.mk.inj hHz).1
    exact hEff.not_stronglyDominates ⟨hxD', hGz ▸ hzQ', hHx⟩ hdom
  let H'_t : (X × Z) →L[ℝ] (Y × Z) :=
    ((fderiv ℝ H xHat).comp (ContinuousLinearMap.fst ℝ X Z)).prod
      ((fderiv ℝ G xHat).comp (ContinuousLinearMap.fst ℝ X Z) - ContinuousLinearMap.snd ℝ X Z)
  have hH_t_has : HasStrictFDerivAt H_t H'_t pHat :=
    (hH_strict.comp pHat (ContinuousLinearMap.fst ℝ X Z).hasStrictFDerivAt).prodMk
      ((hG_strict.comp pHat (ContinuousLinearMap.fst ℝ X Z).hasStrictFDerivAt).sub
        (ContinuousLinearMap.snd ℝ X Z).hasStrictFDerivAt)
  have hH_t_fderiv : fderiv ℝ H_t pHat = H'_t := hH_t_has.hasFDerivAt.fderiv
  have hH_t_surj : Function.Surjective (fderiv ℝ H_t pHat) := by
    rw [hH_t_fderiv]; rintro ⟨y, z⟩
    obtain ⟨x, hx⟩ := hH_surj y
    refine ⟨(x, fderiv ℝ G xHat x - z), ?_⟩
    ext <;> simp [H'_t, hx]
  have hd_crit := mem_criticalDirections_iff.mp hd
  have hd_t : d_t ∈ criticalDirections f_t H_t (fun p : X × Z ↦ p) Q_t pHat := by
    rw [mem_criticalDirections_id_iff]
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · rw [gateauxDeriv_fst_eq (hf j |>.1 xHat hxD) (G xHat) d_t]; exact hd_crit.1 j
    · rw [hH_t_fderiv]; ext <;> simp [H'_t, d_t, hd_crit.2.1]
    · rw [closure_posCone_univ_prod_sub]
      exact ⟨Set.mem_univ _, hd_crit.2.2⟩
  obtain ⟨μ, pStar, yzStar, hμ, hne, hpStar_cone, hpStar_dt, hfo_t, hsec_t⟩ :=
    main_result_of_descent (hD.prod isOpen_univ) (convex_univ.prod hQ_conv) hQ_t_int hEff_t
      (hH_t_fderiv.symm ▸ hH_t_has) hH_t_surj hd_t
      (fun j ↦ linearizedDescentSet_fst_subset_secondOrderDescentVar hBX hD (hf j) hxD (G xHat)
        (fderiv ℝ G xHat d) (hd_crit.1 j))
      (fun j ↦ linearizedDescentSet_fst_subset_secondOrderDescentVar hBX hD (hf j) hxD (G xHat)
        0 (by simp))
      (hK_conv.prod hM_conv) hKM_sub
  let yStar : StrongDual ℝ Y := yzStar.comp (ContinuousLinearMap.inl ℝ Y Z)
  let zStar : StrongDual ℝ Z := yzStar.comp (ContinuousLinearMap.inr ℝ Y Z)
  have hpStar_decomp := (dualNormalCone_univ_prod Q xHat (G xHat) ▸ hpStar_cone)
  have hpStar_inl : pStar.comp (ContinuousLinearMap.inl ℝ X Z) = 0 := hpStar_decomp.1
  have hpStar_inr : pStar.comp (ContinuousLinearMap.inr ℝ X Z) ∈ dualNormalCone Q (G xHat) :=
    hpStar_decomp.2
  have hfo_on : ∀ u : X, ∀ v : Z,
      (∑ j : Fin m, μ j * gateauxDeriv ℝ (f j) xHat u) +
        yStar (fderiv ℝ H xHat u) + zStar (fderiv ℝ G xHat u - v) + pStar (u, v) = 0 := fun u v ↦ by
    have h0 := congrArg (fun φ : StrongDual ℝ (X × Z) ↦ φ (u, v)) hfo_t
    change (∑ j : Fin m, μ j • gateauxDeriv ℝ (f_t j) pHat) (u, v) +
      adjointCLM (fderiv ℝ H_t pHat) yzStar (u, v) + pStar (u, v) = 0 at h0
    dsimp only [f_t] at h0
    simp only [clm_fin_sum_apply, adjointCLM_apply_apply, hH_t_fderiv, smul_apply,
      smul_eq_mul] at h0
    have hyz_split : yzStar (H'_t (u, v)) = yStar (fderiv ℝ H xHat u) +
        zStar (fderiv ℝ G xHat u - v) := by
      have hvec : H'_t (u, v) =
          ContinuousLinearMap.inl ℝ Y Z (fderiv ℝ H xHat u) +
            ContinuousLinearMap.inr ℝ Y Z (fderiv ℝ G xHat u - v) := by
        ext <;> simp [H'_t]
      rw [hvec, map_add]; rfl
    have hfst_sum : (∑ j : Fin m, μ j * gateauxDeriv ℝ (fun p : X × Z ↦ f j p.1) pHat (u, v)) =
        ∑ j : Fin m, μ j * gateauxDeriv ℝ (f j) xHat u :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show pHat = (xHat, G xHat) from rfl,
          gateauxDeriv_fst_eq ((hf j).1 xHat hxD) (G xHat) (u, v)]
    rw [hfst_sum, hyz_split] at h0
    linarith
  have hpStar_inr_eq : pStar.comp (ContinuousLinearMap.inr ℝ X Z) = zStar := by
    ext v
    have h0 := hfo_on 0 v
    simp only [map_zero, mul_zero, Finset.sum_const_zero, zero_sub, map_neg, zero_add] at h0
    change pStar (0, v) = zStar v
    linarith
  have hzStar_cone : zStar ∈ dualNormalCone Q (G xHat) := hpStar_inr_eq ▸ hpStar_inr
  have hpStar_eq_zStar : ∀ u : X, ∀ v : Z, pStar (u, v) = zStar v := fun u v ↦ by
    have huv : (u, v) = ContinuousLinearMap.inl ℝ X Z u + ContinuousLinearMap.inr ℝ X Z v := by
      ext <;> simp
    rw [huv, map_add]
    have h1 : pStar (ContinuousLinearMap.inl ℝ X Z u) =
        (pStar.comp (ContinuousLinearMap.inl ℝ X Z)) u := rfl
    have h2 : pStar (ContinuousLinearMap.inr ℝ X Z v) =
        (pStar.comp (ContinuousLinearMap.inr ℝ X Z)) v := rfl
    rw [h1, hpStar_inl, zero_apply, zero_add, h2, hpStar_inr_eq]
  have hzStar_Gd : zStar (fderiv ℝ G xHat d) = 0 := by
    have h0 := hpStar_dt
    rw [hpStar_eq_zStar] at h0
    exact h0
  have hfo_X : (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
      adjointCLM (fderiv ℝ H xHat) yStar + adjointCLM (fderiv ℝ G xHat) zStar = 0 := by
    ext u
    have h0 := hfo_on u 0
    rw [sub_zero, hpStar_eq_zStar u 0, map_zero, add_zero] at h0
    simp only [add_apply, zero_apply, smul_apply, clm_fin_sum_apply, adjointCLM_apply_apply,
      smul_eq_mul]
    exact h0
  have hsup_f_eq : ∀ j : Fin m,
      sSup ((fun L : (X × Z) →L[ℝ] ℝ ↦ L d_t) '' clarkeSecondOrderSubdiff (f_t j) pHat d_t) =
        sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff (f j) xHat d) := fun j ↦
    le_antisymm
      (sSup_clarkeSecondOrderSubdiff_fst_le hD (hf j) hxD (G xHat) d (fderiv ℝ G xHat d))
      (le_sSup_clarkeSecondOrderSubdiff_fst hD (hf j) hxD (G xHat) d (fderiv ℝ G xHat d))
  have hQ_t_sup : supportFun (evalPairing (X × Z)) (secondOrderInteriorSet Q_t pHat d_t) pStar =
      supportFun (evalPairing Z) (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)) zStar := by
    rw [secondOrderInteriorSet_univ_prod]
    exact supportFun_univ_prod_eq _ hpStar_eq_zStar
  have hsec_X : supportFun (evalPairing Y) K (-yStar) +
      supportFun (evalPairing Z) M (-zStar) +
      (2 : EReal) * supportFun (evalPairing Z)
        (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)) zStar ≤
      ((∑ j : Fin m, μ j *
        sSup ((fun L : X →L[ℝ] ℝ ↦ L d) ''
          clarkeSecondOrderSubdiff (f j) xHat d) : ℝ) : EReal) := by
    have hKM := supportFun_prod_le K M yzStar
    rw [hQ_t_sup] at hsec_t
    simp_rw [hsup_f_eq] at hsec_t
    exact (add_le_add_left hKM
      ((2 : EReal) * supportFun (evalPairing Z)
        (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)) zStar)).trans hsec_t
  refine ⟨μ, yStar, zStar, hμ, ?_, hzStar_cone, hzStar_Gd, hfo_X, hsec_X⟩
  rcases hne with hμ_ne | hp_ne | hyz_ne
  · exact Or.inl hμ_ne
  · refine Or.inr (Or.inr fun hz0 ↦ hp_ne (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_))
    change pStar (u, v) = 0; rw [hpStar_eq_zStar u v, hz0]; rfl
  · by_cases hy0 : yStar = 0
    · refine Or.inr (Or.inr fun hz0 ↦ hyz_ne (ContinuousLinearMap.ext fun ⟨y, z⟩ ↦ ?_))
      change yzStar (y, z) = 0
      have hvec : (y, z) = ContinuousLinearMap.inl ℝ Y Z y + ContinuousLinearMap.inr ℝ Y Z z := by
        ext <;> simp
      rw [hvec, map_add]
      have h1 : yzStar (ContinuousLinearMap.inl ℝ Y Z y) = yStar y := rfl
      have h2 : yzStar (ContinuousLinearMap.inr ℝ Y Z z) = zStar z := rfl
      rw [h1, h2, hy0, hz0]; simp
    · exact Or.inr (Or.inl hy0)

/-- Singleton specialization of **Theorem 3.3** (`main.tex`, lines 611–634, 765–777) for `K = {k₀}`
and `M = {m₀}`: holds assuming only that `Set.range (fderiv ℝ H xHat)` is closed (without
surjectivity of `fderiv ℝ H xHat`). -/
theorem main_result_1_singleton {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hBX : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
    {D : Set X} (hD : IsOpen D) {Q : Set Z} (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    {m : ℕ} {f : Fin m → X → ℝ} (hf : ∀ j : Fin m, IsGateauxC11On D (f j))
    {H : X → Y} {G : X → Z} {xHat d : X}
    (hEff : Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D G Q H)
      (fun x j ↦ f j x) xHat)
    (hH_strict : HasStrictFDerivAt H (fderiv ℝ H xHat) xHat)
    (hG_strict : HasStrictFDerivAt G (fderiv ℝ G xHat) xHat)
    (hH_range : IsClosed (Set.range (fderiv ℝ H xHat)))
    (hd : d ∈ criticalDirections f H G Q xHat)
    {k₀ : Y} {m₀ : Z}
    (hkm₀ : (k₀, m₀) ∈
      secondOrderWeakDirDeriv (fun p : X × Z ↦ (H p.1, G p.1 - p.2)) (xHat, G xHat)
        (d, fderiv ℝ G xHat d)) :
    ∃ (μ : Fin m → ℝ) (yStar : StrongDual ℝ Y) (zStar : StrongDual ℝ Z),
      (∀ j, 0 ≤ μ j) ∧
      (μ ≠ 0 ∨ yStar ≠ 0 ∨ zStar ≠ 0) ∧
      zStar ∈ dualNormalCone Q (G xHat) ∧
      zStar (fderiv ℝ G xHat d) = 0 ∧
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
        adjointCLM (fderiv ℝ H xHat) yStar + adjointCLM (fderiv ℝ G xHat) zStar = 0 ∧
      supportFun (evalPairing Y) ({k₀} : Set Y) (-yStar) +
        supportFun (evalPairing Z) ({m₀} : Set Z) (-zStar) +
        (2 : EReal) * supportFun (evalPairing Z)
          (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)) zStar ≤
        ((∑ j : Fin m, μ j *
          sSup ((fun L : X →L[ℝ] ℝ ↦ L d) ''
            clarkeSecondOrderSubdiff (f j) xHat d) : ℝ) : EReal) := by
  by_cases hsurj : Function.Surjective (fderiv ℝ H xHat)
  · have hsub : ({k₀} : Set Y) ×ˢ ({m₀} : Set Z) ⊆
        secondOrderWeakDirDeriv (fun p : X × Z ↦ (H p.1, G p.1 - p.2)) (xHat, G xHat)
          (d, fderiv ℝ G xHat d) := by
      rintro ⟨y, z⟩ ⟨rfl, rfl⟩; exact hkm₀
    exact main_result_1 hBX hD hQ_conv hQ_int hf hEff hH_strict hG_strict hsurj hd
      (convex_singleton k₀) (convex_singleton m₀) hsub
  · obtain ⟨y₀, hy₀_ne, hy₀_adj⟩ := exists_dual_eq_zero_on_range_of_not_surjective hH_range hsurj
    have hxQ : G xHat ∈ Q := (mem_constrainedFeasibleSet_iff.mp hEff.mem).2.1
    let yStar : StrongDual ℝ Y := if 0 ≤ y₀ k₀ then y₀ else -y₀
    have hyStar_ne : yStar ≠ 0 := by
      dsimp [yStar]; split_ifs <;> simp [hy₀_ne]
    have hyStar_adj : adjointCLM (fderiv ℝ H xHat) yStar = 0 := by
      dsimp [yStar]; split_ifs
      · exact hy₀_adj
      · ext x
        have hx0 : y₀ (fderiv ℝ H xHat x) = 0 := by
          rw [← adjointCLM_apply_apply]; exact ContinuousLinearMap.ext_iff.mp hy₀_adj x
        change -y₀ (fderiv ℝ H xHat x) = 0
        rw [hx0, neg_zero]
    have hyStar_k₀ : (-yStar) k₀ ≤ 0 := by
      dsimp [yStar]; split_ifs with hpos
      · simp [hpos]
      · push Not at hpos; simp [hpos.le]
    refine ⟨0, yStar, 0, fun _ ↦ le_rfl, Or.inr (Or.inl hyStar_ne),
      zero_mem_dualNormalCone hxQ, by simp, ?_, ?_⟩
    · simp [hyStar_adj]
    · rw [supportFun_evalPairing_singleton, supportFun_evalPairing_singleton,
        neg_apply, neg_apply, zero_apply, neg_zero]
      have hQ_le : supportFun (evalPairing Z)
          (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)) (0 : StrongDual ℝ Z) ≤ 0 :=
        supportFun_zero_nonpos _
      have h2Q : (2 : EReal) * supportFun (evalPairing Z)
          (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)) (0 : StrongDual ℝ Z) ≤ 0 := by
        calc (2 : EReal) * supportFun (evalPairing Z)
              (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)) (0 : StrongDual ℝ Z)
            ≤ (2 : EReal) * 0 := mul_le_mul_of_nonneg_left hQ_le (by norm_num)
          _ = 0 := by simp
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, EReal.coe_zero, add_zero]
      calc (((-yStar k₀ : ℝ)) : EReal) +
            (2 : EReal) * supportFun (evalPairing Z)
              (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)) (0 : StrongDual ℝ Z)
          ≤ (0 : EReal) + 0 := add_le_add (EReal.coe_nonpos.2 hyStar_k₀) h2Q
        _ = 0 := by simp

/-- **Remark 3.5** (`main.tex`, lines 780–783): applying `main_result_1_singleton` at the critical
direction `d = 0` yields nonemptiness of the set of first-order Lagrange multipliers
`(μ, yStar, zStar) ≠ 0` at any weak Pareto efficient solution `xHat` of `(P)` whenever
`Set.range (fderiv ℝ H xHat)` is closed. -/
theorem lagrangeMultipliers_nonempty {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hBX : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
    {D : Set X} (hD : IsOpen D) {Q : Set Z} (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    {m : ℕ} {f : Fin m → X → ℝ} (hf : ∀ j : Fin m, IsGateauxC11On D (f j))
    {H : X → Y} {G : X → Z} {xHat : X}
    (hEff : Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D G Q H)
      (fun x j ↦ f j x) xHat)
    (hH_strict : HasStrictFDerivAt H (fderiv ℝ H xHat) xHat)
    (hG_strict : HasStrictFDerivAt G (fderiv ℝ G xHat) xHat)
    (hH_range : IsClosed (Set.range (fderiv ℝ H xHat))) :
    ∃ (μ : Fin m → ℝ) (yStar : StrongDual ℝ Y) (zStar : StrongDual ℝ Z),
      (∀ j, 0 ≤ μ j) ∧
      (μ ≠ 0 ∨ yStar ≠ 0 ∨ zStar ≠ 0) ∧
      zStar ∈ dualNormalCone Q (G xHat) ∧
      (∑ j : Fin m, μ j • gateauxDeriv ℝ (f j) xHat) +
        adjointCLM (fderiv ℝ H xHat) yStar + adjointCLM (fderiv ℝ G xHat) zStar = 0 := by
  have hxQ : G xHat ∈ Q := (mem_constrainedFeasibleSet_iff.mp hEff.mem).2.1
  have h00 : ((0 : Y), (0 : Z)) ∈
      secondOrderWeakDirDeriv (fun p : X × Z ↦ (H p.1, G p.1 - p.2)) (xHat, G xHat)
        (0, fderiv ℝ G xHat 0) := by
    rw [map_zero]
    exact zero_mem_secondOrderWeakDirDeriv_zero_aux _ _
  obtain ⟨μ, yStar, zStar, hμ, hne, hzStar, _, hfo, _⟩ :=
    main_result_1_singleton hBX hD hQ_conv hQ_int hf hEff hH_strict hG_strict hH_range
      (zero_mem_criticalDirections hxQ) h00
  exact ⟨μ, yStar, zStar, hμ, hne, hzStar, hfo⟩

end MainTheorems

end Papers.arxiv_1909_09795
