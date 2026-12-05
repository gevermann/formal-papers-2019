module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moshayedi, Fabio Musio, "Computation
   of Kontsevich Weights of Connection and Curvature Graphs for Symplectic Poisson Structures",
   arXiv:1912.08742, https://arxiv.org/abs/1912.08742, DOI:
   https://doi.org/10.4310/ATMP.2021.v25.n5.a5. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_08742.ModifiedConnection

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Fedosov Globalization: Order-by-Order Equations and All-Orders Existence of `γ`

Formalization of the `ħ`-graded Fedosov curvature equations (Eqs. `(95)`–`(101)`), closedness of
the `ħ^1` star-bracket obstruction, and all-orders recursive existence of a smooth 1-form `γ`
making `\overline{\mathcal{D}}_G` flat (`fedosovCurvature = 0`), from Moshayedi and Musio
(`arXiv:1912.08742v2`, Section 3.4).

## Main declarations

- `coeff_zero_fedosovCurvature`: order-`ħ^0` equation `d_G γ₀ = 0` (Eq. `(99)`).
- `coeff_one_fedosovCurvature`: order-`ħ^1` equation `-F_1 + d_G γ_1 + (γ_0 ⋆ γ_0)_1 = 0`.
- `grothendieckConnTwoForm_starBracket_one_eq_zero`: `d_G`-closedness of `(γ₀ ⋆ γ₀)_1`.
- `exists_flat_modifiedDeformedConn_of_closed_zero`, `exists_flat_modifiedDeformedConn`:
  all-orders existence of a smooth flat modification `γ`.

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`), Section 3.4 (Eqs. `(95)`–`(101)`,
lines `1599–1632`).

## Formalization notes

- Eq. `(95)` (line `1600`) prints `+F^M` instead of `-F^M` and Eq. `(101)` (line `1629`) prints
  `+F_1` instead of `-F_1`.
- The prose after Eq. `(99)` (lines `1623–1626`) describes the solution of `D_G γ_0 = 0` as a
  `0`-form pullback `\mathsf{T}\phi^* f` via `H^0_{D_G}` instead of a `D_G`-exact `1`-form
  `γ_0 = D_G σ_0` via `H^1_{D_G} = 0`. Here `exists_flat_modifiedDeformedConn_of_closed_zero`
  handles any smooth `D_G`-closed `1`-form `γ₀`, and `exists_flat_modifiedDeformedConn` builds the
  standard `γ₀ = 0` solution.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open MvPowerSeries

section FedosovExistence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma grothendieckConn_sub'' (φ : FormalExpMap ι)
    {σ τ : (ι → ℝ) → MvPowerSeries ι ℝ} {x : ι → ℝ} {l : ι}
    (hσ : ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (σ y)) x)
    (hτ : ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (τ y)) x) :
    grothendieckConn φ (fun y ↦ σ y - τ y) x l =
      grothendieckConn φ σ x l - grothendieckConn φ τ x l := by
  have hneg : ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (-τ y)) x := fun α ↦ by
    simpa only [map_neg] using (hτ α).fun_neg
  rw [show (fun y ↦ σ y - τ y) = σ + fun y ↦ -τ y from funext fun y ↦ sub_eq_add_neg _ _,
    grothendieckConn_add φ hσ hneg]
  have hn : grothendieckConn φ (fun y ↦ -τ y) x l = -grothendieckConn φ τ x l := by
    apply sub_eq_zero.mp; rw [sub_neg_eq_add]
    have h0 := grothendieckConn_add φ hτ hneg (l := l)
    rw [show τ + (fun y ↦ -τ y) = fun _ ↦ (0 : MvPowerSeries ι ℝ) from
        funext fun y ↦ add_neg_cancel _,
      show (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) = fun _ ↦ C (0 : ℝ) from
        funext fun _ ↦ (map_zero (C : ℝ →+* MvPowerSeries ι ℝ)).symm,
      grothendieckConn_C] at h0
    rw [add_comm] at h0; exact h0.symm
  rw [hn, sub_eq_add_neg]

/-- Order-`ħ^0` part of `fedosovCurvature` is `d_G γ₀` (Section 3.4, Eq. `(99)`). -/
theorem coeff_zero_fedosovCurvature (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    PowerSeries.coeff 0 (fedosovCurvature φ P γ x a b) =
      grothendieckConnOneForm φ (fun y l ↦ PowerSeries.coeff 0 (γ y l)) x a b := by
  simp only [fedosovCurvature_def, deformedConnOneForm_def, starWedge_def, map_add, map_sub,
    map_neg, coeff_weylCurv, weylCurvTerm_even (by decide : Even 0), neg_zero, zero_add,
    coeff_zero_deformedConn, coeff_zero_symplecticStar]
  rw [mul_comm (PowerSeries.coeff 0 (γ x b)), sub_self, add_zero]; rfl

/-- Order-`ħ^1` part of `fedosovCurvature` (corrected sign of Section 3.4, Eq. `(101)`). -/
theorem coeff_one_fedosovCurvature (φ : FormalExpMap ι) (P : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ)
    (γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (a b : ι) :
    PowerSeries.coeff 1 (fedosovCurvature φ P γ x a b) =
      -weylCurvTerm 1 (grothendieckR φ x) (P x) a b +
        grothendieckConnOneForm φ (fun y l ↦ PowerSeries.coeff 1 (γ y l)) x a b +
        (symplecticStarTerm 1 (P x) (PowerSeries.coeff 0 (γ x a)) (PowerSeries.coeff 0 (γ x b)) -
          symplecticStarTerm 1 (P x) (PowerSeries.coeff 0 (γ x b))
            (PowerSeries.coeff 0 (γ x a))) := by
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  simp only [fedosovCurvature_def, deformedConnOneForm_def, starWedge_def, map_add, map_sub,
    map_neg, coeff_weylCurv, coeff_deformedConn, coeff_symplecticStar, ha1,
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, deformedConnTerm_zero, deformedConnTerm_odd (by decide : Odd 1),
    symplecticStarTerm_zero, add_zero, grothendieckConn_apply, grothendieckConnOneForm_def]
  ring

/-- For any smooth `D_G`-closed `1`-form `γ₀`, its `ħ^1` star-bracket `2`-form is `D_G`-closed
(Section 3.4, line `1631`). -/
theorem grothendieckConnTwoForm_starBracket_one_eq_zero (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    {γ₀ : (ι → ℝ) → ι → MvPowerSeries ι ℝ}
    (hγ₀_smooth : ∀ a α, ContDiff ℝ ⊤ (fun y ↦ coeff α (γ₀ y a)))
    (hγ₀_closed : ∀ x a b, grothendieckConnOneForm φ γ₀ x a b = 0)
    (x : ι → ℝ) (a b c : ι) :
    grothendieckConnTwoForm φ (fun y u v ↦
        symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y u) (γ₀ y v) -
          symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y v) (γ₀ y u)) x a b c = 0 := by
  let γC : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ) := fun y l ↦ PowerSeries.C (γ₀ y l)
  have hγC_smooth : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (γC y u))) :=
    fun u m α ↦ by
      cases m with
      | zero => simpa [γC] using hγ₀_smooth u α
      | succ k => simp [γC, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero k), contDiff_const]
  have h0 : ∀ y u v,
      PowerSeries.coeff 0 (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γC y u v) = 0 :=
    fun y u v ↦ by
      rw [coeff_zero_fedosovCurvature]
      simpa [γC] using hγ₀_closed y u v
  have hc := congrArg (PowerSeries.coeff 1)
    (modifiedDeformedConn_fedosovCurvature_cyclic_const φ hπ_skew hω_skew hinv hpres
      hγC_smooth x a b c)
  have hterm : ∀ u v w : ι, PowerSeries.coeff 1
      (modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γC
        (fun y ↦ fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γC y v w) x u) =
      grothendieckConn φ (fun y ↦
        -weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) v w +
          (symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y v) (γ₀ y w) -
            symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y w) (γ₀ y v))) x u :=
    fun u v w ↦ by
      have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      have hsub1 : ∀ y,
          PowerSeries.coeff 1 (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γC y v w) =
          -weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) v w +
            (symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y v) (γ₀ y w) -
              symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y w) (γ₀ y v)) := fun y ↦ by
        have h1 := coeff_one_fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γC y v w
        simp only [γC, PowerSeries.coeff_zero_C, PowerSeries.coeff_C_of_ne_zero one_ne_zero] at h1
        have hD0 : grothendieckConnOneForm φ (fun _ _ ↦ (0 : MvPowerSeries ι ℝ)) y v w = 0 := by
          have h0' : (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) = fun _ ↦ C 0 :=
            funext fun _ ↦ (map_zero _).symm
          simp [grothendieckConnOneForm_def, h0', grothendieckConn_C]
        rw [hD0, add_zero] at h1; exact h1
      have hst1_r : ∀ A : MvPowerSeries ι ℝ,
          symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) A 0 = 0 := fun A ↦ by
        simp [symplecticStarTerm_def, bivectorContract_one]
      have hst1_l : ∀ A : MvPowerSeries ι ℝ,
          symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) 0 A = 0 := fun A ↦ by
        simp [symplecticStarTerm_def, bivectorContract_one]
      simp only [modifiedDeformedConn_def, map_add, map_sub, coeff_deformedConn,
        coeff_symplecticStar, ha1, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)),
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, deformedConnTerm_zero,
        deformedConnTerm_odd (by decide : Odd 1), symplecticStarTerm_zero, h0, zero_mul, mul_zero,
        add_zero, hsub1, hst1_r, hst1_l, grothendieckConn_apply]
      rw [mul_comm (PowerSeries.coeff 0 (γC x u))]; abel
  have h1s : ∀ u v : ι, (fun y ↦ -weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) u v +
      (symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y u) (γ₀ y v) -
        symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y v) (γ₀ y u))) =
      (fun y ↦ -weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) u v) +
      fun y ↦ symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y u) (γ₀ y v) -
        symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y v) (γ₀ y u) := fun _ _ ↦ rfl
  have hwc_diff : ∀ u v α, DifferentiableAt ℝ (fun y ↦ coeff α
      (weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) u v)) x := fun u v α ↦ by
    simpa only [coeff_weylCurv] using
      (smooth_coeff_weylCurv_const φ π₀ u v 1 α).differentiable (by simp) x
  have hbr_diff : ∀ u v α, DifferentiableAt ℝ (fun y ↦ coeff α
      (symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y u) (γ₀ y v) -
        symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y v) (γ₀ y u))) x := fun u v α ↦ by
    have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    have h1 : ∀ y, symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y u) (γ₀ y v) -
        symplecticStarTerm 1 (fun i j ↦ C (π₀ i j)) (γ₀ y v) (γ₀ y u) =
        PowerSeries.coeff 1 (starWedge (fun _ i j ↦ C (π₀ i j)) γC y u v) := fun y ↦ by
      simp [γC, starWedge_def, coeff_symplecticStar, ha1,
        Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)),
        PowerSeries.coeff_C_of_ne_zero one_ne_zero]
    simp_rw [h1, starWedge_def, map_sub]
    exact ((smooth_coeff_symplecticStar_const π₀ (hγC_smooth u) (hγC_smooth v) 1 α).differentiable
      (by simp) x).sub
      ((smooth_coeff_symplecticStar_const π₀ (hγC_smooth v) (hγC_smooth u) 1 α).differentiable
      (by simp) x)
  have hneg : ∀ u v, grothendieckConn φ
      (fun y ↦ -weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) u v) x =
      -grothendieckConn φ
      (fun y ↦ weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) u v) x := fun u v ↦ by
    ext w
    rw [show (fun y ↦ -weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) u v) =
        fun y ↦ 0 - weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) u v from
        funext fun _ ↦ (zero_sub _).symm,
      grothendieckConn_sub'' φ (fun _ ↦ differentiableAt_const _) (hwc_diff u v)]
    have hc0 : grothendieckConn φ (fun _ ↦ (0 : MvPowerSeries ι ℝ)) x w = 0 := by
      simpa only [map_zero] using grothendieckConn_C φ 0 x w
    simp [hc0]
  simp only [map_add, map_zero, hterm] at hc
  rw [h1s b c, h1s c a, h1s a b,
    grothendieckConn_add φ (fun α ↦ by simpa only [map_neg] using (hwc_diff b c α).fun_neg)
      (hbr_diff b c),
    grothendieckConn_add φ (fun α ↦ by simpa only [map_neg] using (hwc_diff c a α).fun_neg)
      (hbr_diff c a),
    grothendieckConn_add φ (fun α ↦ by simpa only [map_neg] using (hwc_diff a b α).fun_neg)
      (hbr_diff a b)] at hc
  have hneg_a : grothendieckConn φ (fun y ↦ -weylCurvTerm 1 (grothendieckR φ y)
      (fun i j ↦ C (π₀ i j)) b c) x a = -grothendieckConn φ
      (fun y ↦ weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) b c) x a :=
    congrFun (hneg b c) a
  have hneg_b : grothendieckConn φ (fun y ↦ -weylCurvTerm 1 (grothendieckR φ y)
      (fun i j ↦ C (π₀ i j)) c a) x b = -grothendieckConn φ
      (fun y ↦ weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) c a) x b :=
    congrFun (hneg c a) b
  have hneg_c : grothendieckConn φ (fun y ↦ -weylCurvTerm 1 (grothendieckR φ y)
      (fun i j ↦ C (π₀ i j)) a b) x c = -grothendieckConn φ
      (fun y ↦ weylCurvTerm 1 (grothendieckR φ y) (fun i j ↦ C (π₀ i j)) a b) x c :=
    congrFun (hneg a b) c
  rw [hneg_a, hneg_b, hneg_c] at hc
  have hwb := grothendieckConn_weylCurv_one_cyclic_const φ hπ_skew hω_skew hinv hpres x a b c
  rw [grothendieckConnTwoForm_def]; linear_combination hc + hwb

private structure FedosovApprox (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ) (k : ℕ) where
  seq : ℕ → (ι → ℝ) → ι → MvPowerSeries ι ℝ
  smooth : ∀ m a α, ContDiff ℝ ⊤ (fun x ↦ coeff α (seq m x a))
  vanish_gt : ∀ m > k, ∀ x a, seq m x a = 0
  curv_zero : ∀ m ≤ k, ∀ x a b,
    PowerSeries.coeff m (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j))
      (fun y l ↦ PowerSeries.mk fun r ↦ seq r y l) x a b) = 0

private lemma coeff_fedosovCurvature_congr_lt (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    {γ₁ γ₂ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)} {m : ℕ}
    (h : ∀ r ≤ m, ∀ x a, PowerSeries.coeff r (γ₁ x a) = PowerSeries.coeff r (γ₂ x a))
    (x : ι → ℝ) (a b : ι) :
    PowerSeries.coeff m (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ₁ x a b) =
      PowerSeries.coeff m (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ₂ x a b) := by
  simp only [fedosovCurvature_def, deformedConnOneForm_def, starWedge_def, map_add, map_sub,
    map_neg, coeff_weylCurv, coeff_deformedConn, coeff_symplecticStar]
  congr 1
  · congr 1
    congr 1
    · rw [show (fun y ↦ PowerSeries.coeff m (γ₁ y b)) = fun y ↦ PowerSeries.coeff m (γ₂ y b) from
          funext fun y ↦ h m le_rfl y b]
      congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : p.2 ≤ m := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [h p.2 hp2 x b]
    · rw [show (fun y ↦ PowerSeries.coeff m (γ₁ y a)) = fun y ↦ PowerSeries.coeff m (γ₂ y a) from
          funext fun y ↦ h m le_rfl y a]
      congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : p.2 ≤ m := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [h p.2 hp2 x a]
  · congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : q.1 ≤ m := by
        have h1 := Finset.mem_antidiagonal.mp hp
        have h2 := Finset.mem_antidiagonal.mp hq; omega
      have hq2 : q.2 ≤ m := by
        have h1 := Finset.mem_antidiagonal.mp hp
        have h2 := Finset.mem_antidiagonal.mp hq; omega
      rw [h q.1 hq1 x a, h q.2 hq2 x b]
    · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : q.1 ≤ m := by
        have h1 := Finset.mem_antidiagonal.mp hp
        have h2 := Finset.mem_antidiagonal.mp hq; omega
      have hq2 : q.2 ≤ m := by
        have h1 := Finset.mem_antidiagonal.mp hp
        have h2 := Finset.mem_antidiagonal.mp hq; omega
      rw [h q.1 hq1 x b, h q.2 hq2 x a]

private lemma coeff_fedosovCurvature_add_at_succ (φ : FormalExpMap ι) (π₀ : ι → ι → ℝ)
    {γPrev : ℕ → (ι → ℝ) → ι → MvPowerSeries ι ℝ} {k : ℕ}
    (h0 : ∀ m > k, ∀ x a, γPrev m x a = 0)
    (δ : (ι → ℝ) → ι → MvPowerSeries ι ℝ) (x : ι → ℝ) (a b : ι) :
    PowerSeries.coeff (k + 1) (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j))
        (fun y l ↦ PowerSeries.mk fun m ↦ if m = k + 1 then δ y l else γPrev m y l) x a b) =
      PowerSeries.coeff (k + 1) (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j))
        (fun y l ↦ PowerSeries.mk fun m ↦ γPrev m y l) x a b) +
      grothendieckConnOneForm φ δ x a b := by
  let γN : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ) :=
    fun y l ↦ PowerSeries.mk fun m ↦ if m = k + 1 then δ y l else γPrev m y l
  let γP : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ) :=
    fun y l ↦ PowerSeries.mk fun m ↦ γPrev m y l
  have hP_gt : ∀ y l, PowerSeries.coeff (k + 1) (γP y l) = 0 := fun y l ↦ by
    simp [γP, h0 (k + 1) (by omega)]
  have hN_eq : ∀ y l, PowerSeries.coeff (k + 1) (γN y l) = δ y l := fun y l ↦ by
    simp [γN]
  have hN_lt : ∀ m ≤ k, ∀ y l, PowerSeries.coeff m (γN y l) = PowerSeries.coeff m (γP y l) :=
    fun m hm y l ↦ by simp [γN, γP, show m ≠ k + 1 by omega]
  have hstar_k : ∀ (g : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)),
      (∀ m ≤ k, ∀ y l, PowerSeries.coeff m (g y l) = PowerSeries.coeff m (γP y l)) →
      PowerSeries.coeff (k + 1) (starWedge (fun _ i j ↦ C (π₀ i j)) g x a b) =
        ∑ t ∈ Finset.range (k + 1), ∑ q ∈ Finset.antidiagonal (k - t),
          (symplecticStarTerm (t + 1) (fun i j ↦ C (π₀ i j))
            (PowerSeries.coeff q.1 (γP x a)) (PowerSeries.coeff q.2 (γP x b)) -
           symplecticStarTerm (t + 1) (fun i j ↦ C (π₀ i j))
            (PowerSeries.coeff q.1 (γP x b)) (PowerSeries.coeff q.2 (γP x a))) := by
    intro g h
    have hsplit : ∀ u v : ι,
        (∑ p ∈ Finset.antidiagonal (k + 1), ∑ q ∈ Finset.antidiagonal p.2,
          symplecticStarTerm p.1 (fun i j ↦ C (π₀ i j))
            (PowerSeries.coeff q.1 (g x u)) (PowerSeries.coeff q.2 (g x v))) =
        (∑ t ∈ Finset.range (k + 1), ∑ q ∈ Finset.antidiagonal (k - t),
          symplecticStarTerm (t + 1) (fun i j ↦ C (π₀ i j))
            (PowerSeries.coeff q.1 (g x u)) (PowerSeries.coeff q.2 (g x v))) +
        ∑ q ∈ Finset.antidiagonal (k + 1),
          PowerSeries.coeff q.1 (g x u) * PowerSeries.coeff q.2 (g x v) := fun u v ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p₁ p₂ ↦
          ∑ q ∈ Finset.antidiagonal p₂,
            symplecticStarTerm p₁ (fun i j ↦ C (π₀ i j))
              (PowerSeries.coeff q.1 (g x u)) (PowerSeries.coeff q.2 (g x v))),
        Finset.sum_range_succ', Nat.sub_zero]
      simp [symplecticStarTerm_zero, show ∀ t : ℕ, k + 1 - (t + 1) = k - t by omega]
    have h0_cancel :
        (∑ q ∈ Finset.antidiagonal (k + 1),
          PowerSeries.coeff q.1 (g x a) * PowerSeries.coeff q.2 (g x b)) -
        (∑ q ∈ Finset.antidiagonal (k + 1),
          PowerSeries.coeff q.1 (g x b) * PowerSeries.coeff q.2 (g x a)) = 0 := by
      have hs : (∑ q ∈ Finset.antidiagonal (k + 1),
          PowerSeries.coeff q.1 (g x a) * PowerSeries.coeff q.2 (g x b)) =
          ∑ q ∈ Finset.antidiagonal (k + 1),
            PowerSeries.coeff q.2 (g x a) * PowerSeries.coeff q.1 (g x b) :=
        (Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (by simp [add_comm]) (fun _ _ ↦ rfl)).symm
      rw [hs, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun q _ ↦ by ring
    simp only [starWedge_def, map_sub, coeff_symplecticStar]
    rw [hsplit a b, hsplit b a, add_sub_add_comm, h0_cancel, add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 : q.1 ≤ k := by have := Finset.mem_antidiagonal.mp hq; omega
    have hq2 : q.2 ≤ k := by have := Finset.mem_antidiagonal.mp hq; omega
    rw [h q.1 hq1 x a, h q.2 hq2 x b, h q.1 hq1 x b, h q.2 hq2 x a]
  have hsw_eq : PowerSeries.coeff (k + 1) (starWedge (fun _ i j ↦ C (π₀ i j)) γN x a b) =
      PowerSeries.coeff (k + 1) (starWedge (fun _ i j ↦ C (π₀ i j)) γP x a b) := by
    rw [hstar_k γN hN_lt, hstar_k γP fun _ _ _ _ ↦ rfl]
  have hd_eq : ∀ u v : ι, PowerSeries.coeff (k + 1)
      (deformedConn φ (fun _ i j ↦ C (π₀ i j)) (fun y ↦ γN y v) x u) =
      PowerSeries.coeff (k + 1)
        (deformedConn φ (fun _ i j ↦ C (π₀ i j)) (fun y ↦ γP y v) x u) +
      grothendieckConn φ (fun y ↦ δ y v) x u := fun u v ↦ by
    have hsplit_d : ∀ (g : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ)),
        (∑ p ∈ Finset.antidiagonal (k + 1), deformedConnTerm p.1 (grothendieckR φ x)
          (fun i j ↦ C (π₀ i j)) (PowerSeries.coeff p.2 (g x v)) u) =
        (∑ t ∈ Finset.range (k + 1), deformedConnTerm (t + 1) (grothendieckR φ x)
          (fun i j ↦ C (π₀ i j)) (PowerSeries.coeff (k - t) (g x v)) u) +
        ∑ j : ι, grothendieckR φ x u j * pderiv (R := ℝ) j (PowerSeries.coeff (k + 1) (g x v)) :=
      fun g ↦ by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p₁ p₂ ↦
            deformedConnTerm p₁ (grothendieckR φ x) (fun i j ↦ C (π₀ i j))
              (PowerSeries.coeff p₂ (g x v)) u),
          Finset.sum_range_succ', Nat.sub_zero, deformedConnTerm_zero]
        simp [show ∀ t : ℕ, k + 1 - (t + 1) = k - t by omega]
    have hb0 : baseDeriv u (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) x = 0 := by
      ext α; simp [coeff_baseDeriv]
    have hsum_eq : (∑ t ∈ Finset.range (k + 1), deformedConnTerm (t + 1) (grothendieckR φ x)
        (fun i j ↦ C (π₀ i j)) (PowerSeries.coeff (k - t) (γN x v)) u) =
        ∑ t ∈ Finset.range (k + 1), deformedConnTerm (t + 1) (grothendieckR φ x)
          (fun i j ↦ C (π₀ i j)) (PowerSeries.coeff (k - t) (γP x v)) u :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hN_lt (k - t) (by omega) x v]
    have hN_fun : (fun y ↦ PowerSeries.coeff (k + 1) (γN y v)) = fun y ↦ δ y v :=
      funext fun y ↦ hN_eq y v
    have hP_fun : (fun y ↦ PowerSeries.coeff (k + 1) (γP y v)) = fun _ ↦ 0 :=
      funext fun y ↦ hP_gt y v
    simp only [coeff_deformedConn]
    rw [hsplit_d γN, hsplit_d γP, hN_fun, hP_fun, hN_eq x v, hP_gt x v, hb0, zero_add, hsum_eq,
      grothendieckConn_apply]
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    abel
  change PowerSeries.coeff (k + 1) (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γN x a b) =
    PowerSeries.coeff (k + 1) (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP x a b) +
      grothendieckConnOneForm φ δ x a b
  simp only [fedosovCurvature_def, deformedConnOneForm_def, map_add, map_sub, map_neg, hsw_eq,
    hd_eq a b, hd_eq b a, grothendieckConnOneForm_def]
  abel

private noncomputable def fedosovApproxStep (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (k : ℕ) (prev : FedosovApprox φ π₀ k) :
    { next : FedosovApprox φ π₀ (k + 1) //
        (∀ m ≤ k, ∀ x a, next.seq m x a = prev.seq m x a) ∧
        (∀ x a, constantCoeff (next.seq (k + 1) x a) = 0) } := by
  let γP : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ) :=
    fun y l ↦ PowerSeries.mk fun m ↦ prev.seq m y l
  have hγP_smooth : ∀ u m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (γP y u))) :=
    fun u m α ↦ by simpa [γP] using prev.smooth m u α
  let Θ : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ := fun x a b ↦
    -PowerSeries.coeff (k + 1) (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP x a b)
  have hΘ_smooth : ∀ a b α, ContDiff ℝ ⊤ (fun x ↦ coeff α (Θ x a b)) := fun a b α ↦ by
    simpa [Θ, map_neg] using
      (smooth_coeff_fedosovCurvature_const φ π₀ hγP_smooth a b (k + 1) α).neg
  have hΘ_skew : ∀ x a b, Θ x b a = -Θ x a b := fun x a b ↦ by
    dsimp only [Θ]
    rw [fedosovCurvature_skew φ (fun _ u v ↦ by rw [hπ_skew u v, map_neg]), map_neg]
  have hΘ_closed : ∀ x a b c, grothendieckConnTwoForm φ Θ x a b c = 0 := fun x a b c ↦ by
    have hc := congrArg (PowerSeries.coeff (k + 1))
      (modifiedDeformedConn_fedosovCurvature_cyclic_const φ hπ_skew hω_skew hinv hpres
        hγP_smooth x a b c)
    have hlt : ∀ m < k + 1, ∀ y u v,
        PowerSeries.coeff m (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP y u v) = 0 :=
      fun m hm y u v ↦ prev.curv_zero m (by omega) y u v
    have hmod_coeff : ∀ u v w : ι, PowerSeries.coeff (k + 1)
        (modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γP
          (fun y ↦ fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP y v w) x u) =
        grothendieckConn φ (fun y ↦ -Θ y v w) x u := fun u v w ↦ by
      simp only [modifiedDeformedConn_def, map_add, map_sub, coeff_deformedConn]
      have hD_sum : (∑ p ∈ Finset.antidiagonal (k + 1), deformedConnTerm p.1 (grothendieckR φ x)
          (fun i j ↦ C (π₀ i j))
          (PowerSeries.coeff p.2 (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP x v w)) u) =
          ∑ j : ι, grothendieckR φ x u j * pderiv (R := ℝ) j (-Θ x v w) := by
        rw [Finset.sum_eq_single (0, k + 1)]
        · simp [deformedConnTerm_zero, Θ]
        · rintro ⟨p1, p2⟩ hp hne
          have hp2 : p2 < k + 1 := by
            have := Finset.mem_antidiagonal.mp hp
            rcases Nat.eq_zero_or_pos p1 with rfl | hp1
            · exact (hne (Prod.ext rfl (by omega))).elim
            · omega
          simp [hlt p2 hp2 x v w, deformedConnTerm_def]
        · simp
      have hS_zero :
          PowerSeries.coeff (k + 1) (symplecticStar (ι := ι) (fun i j ↦ C (π₀ i j)) (γP x u)
            (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP x v w)) -
          PowerSeries.coeff (k + 1) (symplecticStar (ι := ι) (fun i j ↦ C (π₀ i j))
            (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP x v w) (γP x u)) = 0 := by
        have hsplit_s : ∀ A B : PowerSeries (MvPowerSeries ι ℝ),
            (∑ p ∈ Finset.antidiagonal (k + 1), ∑ q ∈ Finset.antidiagonal p.2,
              symplecticStarTerm p.1 (fun i j ↦ C (π₀ i j))
                (PowerSeries.coeff q.1 A) (PowerSeries.coeff q.2 B)) =
            (∑ t ∈ Finset.range (k + 1), ∑ q ∈ Finset.antidiagonal (k + 1 - (t + 1)),
              symplecticStarTerm (t + 1) (fun i j ↦ C (π₀ i j))
                (PowerSeries.coeff q.1 A) (PowerSeries.coeff q.2 B)) +
            ∑ q ∈ Finset.antidiagonal (k + 1),
              PowerSeries.coeff q.1 A * PowerSeries.coeff q.2 B := fun A B ↦ by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p₁ p₂ ↦
              ∑ q ∈ Finset.antidiagonal p₂, symplecticStarTerm p₁ (fun i j ↦ C (π₀ i j))
                (PowerSeries.coeff q.1 A) (PowerSeries.coeff q.2 B)),
            Finset.sum_range_succ']
          simp only [Nat.sub_zero, symplecticStarTerm_zero]
        have h1 : ∀ t ∈ Finset.range (k + 1),
            (∑ q ∈ Finset.antidiagonal (k + 1 - (t + 1)), symplecticStarTerm (t + 1)
              (fun i j ↦ C (π₀ i j)) (PowerSeries.coeff q.1 (γP x u))
              (PowerSeries.coeff q.2 (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP x v w))) =
              0 := fun t _ ↦ Finset.sum_eq_zero fun q hq ↦ by
            have hq2 : q.2 < k + 1 := by have := Finset.mem_antidiagonal.mp hq; omega
            simp [hlt q.2 hq2 x v w, symplecticStarTerm_def, bivectorContract_def]
        have h2 : ∀ t ∈ Finset.range (k + 1),
            (∑ q ∈ Finset.antidiagonal (k + 1 - (t + 1)), symplecticStarTerm (t + 1)
              (fun i j ↦ C (π₀ i j))
              (PowerSeries.coeff q.1 (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP x v w))
              (PowerSeries.coeff q.2 (γP x u))) = 0 := fun t _ ↦ Finset.sum_eq_zero fun q hq ↦ by
            have hq1 : q.1 < k + 1 := by have := Finset.mem_antidiagonal.mp hq; omega
            simp [hlt q.1 hq1 x v w, symplecticStarTerm_def, bivectorContract_def]
        have hs : (∑ q ∈ Finset.antidiagonal (k + 1), PowerSeries.coeff q.1 (γP x u) *
            PowerSeries.coeff q.2 (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP x v w)) =
            ∑ q ∈ Finset.antidiagonal (k + 1), PowerSeries.coeff q.2 (γP x u) *
            PowerSeries.coeff q.1 (fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γP x v w) :=
          (Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (by simp [add_comm]) (fun _ _ ↦ rfl)).symm
        rw [coeff_symplecticStar, coeff_symplecticStar, hsplit_s, hsplit_s,
          Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
        simp only [Finset.sum_const_zero, zero_add]
        rw [hs, ← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun q _ ↦ by ring
      rw [hD_sum, hS_zero, add_zero, grothendieckConn_apply]
      simp [Θ]
    have hneg_zero : ∀ u v w, grothendieckConn φ (fun y ↦ -Θ y v w) x u =
        -grothendieckConn φ (fun y ↦ Θ y v w) x u := fun u v w ↦ by
      rw [show (fun y ↦ -Θ y v w) = fun y ↦ 0 - Θ y v w from funext fun _ ↦ (zero_sub _).symm,
        grothendieckConn_sub'' φ (fun _ ↦ differentiableAt_const _)
          (fun α ↦ (hΘ_smooth v w α).differentiable (by simp) x)]
      have hc0 : grothendieckConn φ (fun _ ↦ (0 : MvPowerSeries ι ℝ)) x u = 0 := by
        simpa only [map_zero] using grothendieckConn_C φ 0 x u
      rw [hc0, zero_sub]
    simp only [map_add, map_zero, hmod_coeff, hneg_zero] at hc
    rw [grothendieckConnTwoForm_def]; linear_combination -hc
  let hex := exists_grothendieckConn_eq_of_closed_twoForm φ hΘ_smooth hΘ_skew hΘ_closed
  let δ := Classical.choose hex
  have hδ_spec := Classical.choose_spec hex
  let seqNext : ℕ → (ι → ℝ) → ι → MvPowerSeries ι ℝ :=
    fun m y l ↦ if m = k + 1 then δ y l else prev.seq m y l
  refine ⟨⟨seqNext, fun m u α ↦ ?_, fun m hm y u ↦ ?_, fun m hm y u v ↦ ?_⟩,
    fun m hm y u ↦ ?_, fun y u ↦ ?_⟩
  · by_cases hm : m = k + 1
    · rw [show (fun x ↦ coeff α (seqNext m x u)) = fun x ↦ coeff α (δ x u) from
        funext fun x ↦ by simp [seqNext, hm]]
      exact hδ_spec.1 u α
    · rw [show (fun x ↦ coeff α (seqNext m x u)) = fun x ↦ coeff α (prev.seq m x u) from
        funext fun x ↦ by simp [seqNext, hm]]
      exact prev.smooth m u α
  · simp [seqNext, show m ≠ k + 1 by omega, prev.vanish_gt m (by omega) y u]
  · have hm' : m ≤ k ∨ m = k + 1 := by omega
    rcases hm' with hle | rfl
    · rw [coeff_fedosovCurvature_congr_lt φ π₀
        (γ₂ := fun z l ↦ PowerSeries.mk fun r ↦ prev.seq r z l)
        (fun r hr z l ↦ by
          simp [seqNext, show r ≠ k + 1 by omega]) y u v]
      exact prev.curv_zero m hle y u v
    · dsimp only [seqNext]
      rw [coeff_fedosovCurvature_add_at_succ φ π₀ prev.vanish_gt δ y u v,
        hδ_spec.2.2 y u v]
      dsimp only [Θ, γP]; exact add_neg_cancel _
  · simp [seqNext, show m ≠ k + 1 by omega]
  · simpa [seqNext] using hδ_spec.2.1 y u

private noncomputable def fedosovTower (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    {γ₀ : (ι → ℝ) → ι → MvPowerSeries ι ℝ}
    (hγ₀_smooth : ∀ a α, ContDiff ℝ ⊤ (fun y ↦ coeff α (γ₀ y a)))
    (hγ₀_closed : ∀ x a b, grothendieckConnOneForm φ γ₀ x a b = 0) :
    ∀ k : ℕ, FedosovApprox φ π₀ k
  | 0 =>
    { seq := fun m y l ↦ if m = 0 then γ₀ y l else 0
      smooth := fun m a α ↦ by
        by_cases hm : m = 0
        · rw [show (fun x ↦ coeff α (if m = 0 then γ₀ x a else 0)) = fun x ↦ coeff α (γ₀ x a) from
            funext fun x ↦ by simp [hm]]
          exact hγ₀_smooth a α
        · rw [show (fun x ↦ coeff α (if m = 0 then γ₀ x a else 0)) = fun _ ↦ (0 : ℝ) from
            funext fun x ↦ by simp [hm]]
          exact contDiff_const
      vanish_gt := fun m hm y a ↦ by simp [show m ≠ 0 by omega]
      curv_zero := fun m hm x a b ↦ by
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
        rw [coeff_zero_fedosovCurvature]; simp [hγ₀_closed x a b] }
  | k + 1 =>
    (fedosovApproxStep φ hπ_skew hω_skew hinv hpres k
      (fedosovTower φ hπ_skew hω_skew hinv hpres hγ₀_smooth hγ₀_closed k)).1

/-- All-orders existence of a smooth 1-form `γ` with prescribed smooth `D_G`-closed `γ₀`
making `modifiedDeformedConn` completely flat (`fedosovCurvature = 0`). -/
theorem exists_flat_modifiedDeformedConn_of_closed_zero (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    {γ₀ : (ι → ℝ) → ι → MvPowerSeries ι ℝ}
    (hγ₀_smooth : ∀ a α, ContDiff ℝ ⊤ (fun y ↦ coeff α (γ₀ y a)))
    (hγ₀_closed : ∀ x a b, grothendieckConnOneForm φ γ₀ x a b = 0) :
    ∃ γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ),
      (∀ a m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (γ x a)))) ∧
      (∀ x a, PowerSeries.coeff 0 (γ x a) = γ₀ x a) ∧
      (∀ k, 1 ≤ k → ∀ x a, constantCoeff (PowerSeries.coeff k (γ x a)) = 0) ∧
      (∀ x a b, fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ x a b = 0) ∧
      (∀ {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)},
        (∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y)))) →
        ∀ x a b,
          modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
            (fun y ↦ modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ y b) x a =
          modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
            (fun y ↦ modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ y a) x b) := by
  let tower := fedosovTower φ hπ_skew hω_skew hinv hpres hγ₀_smooth hγ₀_closed
  have htower_agree : ∀ {m k : ℕ}, m ≤ k → ∀ r ≤ m, ∀ x a,
      (tower k).seq r x a = (tower m).seq r x a := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => intro _ _ _ _; rfl
    | succ k hmk ih =>
      intro r hr x a
      have hstep := (fedosovApproxStep φ hπ_skew hω_skew hinv hpres k (tower k)).2.1
      exact (hstep r (hr.trans hmk) x a).trans (ih r hr x a)
  let γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ) :=
    fun x a ↦ PowerSeries.mk fun m ↦ (tower m).seq m x a
  have hγ_smooth : ∀ a m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (γ x a))) :=
    fun a m α ↦ by simpa [γ] using (tower m).smooth m a α
  have hγ_curv : ∀ x a b, fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ x a b = 0 := by
    intro x a b; apply PowerSeries.ext; intro m
    rw [coeff_fedosovCurvature_congr_lt φ π₀ (γ₂ := fun y l ↦ PowerSeries.mk fun r ↦
      (tower m).seq r y l) (fun r hr y l ↦ by
        simp [γ, htower_agree hr r le_rfl y l]) x a b, map_zero]
    exact (tower m).curv_zero m le_rfl x a b
  refine ⟨γ, hγ_smooth, fun x a ↦ by simp [γ, tower, fedosovTower], fun k hk x a ↦ ?_, hγ_curv,
    fun hσ x a b ↦ modifiedDeformedConn_flat_of_curvature_eq_zero φ hπ_skew hω_skew hinv hpres
      (fun u m α ↦ hγ_smooth u m α) hγ_curv hσ x a b⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa [γ, tower, fedosovTower] using
    (fedosovApproxStep φ hπ_skew hω_skew hinv hpres m (tower m)).2.2 x a

/-- All-orders existence of a smooth flat modification `γ` starting at `γ₀ = 0` (`constantCoeff = 0`
at every order `ħ^k`). -/
theorem exists_flat_modifiedDeformedConn (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j)) :
    ∃ γ : (ι → ℝ) → ι → PowerSeries (MvPowerSeries ι ℝ),
      (∀ a m α, ContDiff ℝ ⊤ (fun x ↦ coeff α (PowerSeries.coeff m (γ x a)))) ∧
      (∀ x a, PowerSeries.coeff 0 (γ x a) = 0) ∧
      (∀ k x a, constantCoeff (PowerSeries.coeff k (γ x a)) = 0) ∧
      (∀ x a b, fedosovCurvature φ (fun _ i j ↦ C (π₀ i j)) γ x a b = 0) ∧
      (∀ {σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)},
        (∀ m α, ContDiff ℝ ⊤ (fun y ↦ coeff α (PowerSeries.coeff m (σ y)))) →
        ∀ x a b,
          modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
            (fun y ↦ modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ y b) x a =
          modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ
            (fun y ↦ modifiedDeformedConn φ (fun _ i j ↦ C (π₀ i j)) γ σ y a) x b) := by
  have hγ₀_cl : ∀ x a b, grothendieckConnOneForm φ (fun _ _ ↦ (0 : MvPowerSeries ι ℝ)) x a b = 0 :=
    fun x a b ↦ by
      have h0 : (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) = fun _ ↦ C 0 :=
        funext fun _ ↦ (map_zero _).symm
      simp [grothendieckConnOneForm_def, h0, grothendieckConn_C]
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ :=
    exists_flat_modifiedDeformedConn_of_closed_zero φ hπ_skew hω_skew hinv hpres
      (fun _ _ ↦ by simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ι → ℝ ↦ (0 : ℝ))))
      hγ₀_cl
  refine ⟨γ, h1, h2, fun k x a ↦ ?_, h4, h5⟩
  cases k with
  | zero => rw [h2 x a, map_zero]
  | succ m => exact h3 (m + 1) (Nat.le_add_left 1 m) x a

/-- Unconditional joint-hypothesis witness for `grothendieckConnTwoForm_starBracket_one_eq_zero`
and `exists_flat_modifiedDeformedConn_of_closed_zero` on `stdFormalExpMap (Fin 1 ⊕ Fin 1)` with a
nonzero smooth `D_G`-closed `1`-form `γ₀ = D_G (X (Sum.inl 0) ^ 2)`. -/
theorem exists_flat_modifiedDeformedConn_nonzero_closed_witness :
    ∃ (γ₀ : (Fin 1 ⊕ Fin 1 → ℝ) → (Fin 1 ⊕ Fin 1) → MvPowerSeries (Fin 1 ⊕ Fin 1) ℝ)
      (γ : (Fin 1 ⊕ Fin 1 → ℝ) → (Fin 1 ⊕ Fin 1) →
        PowerSeries (MvPowerSeries (Fin 1 ⊕ Fin 1) ℝ)),
      (∀ a α, ContDiff ℝ ⊤ (fun x ↦ coeff α (γ₀ x a))) ∧
      (∀ x a b, grothendieckConnOneForm (stdFormalExpMap (Fin 1 ⊕ Fin 1)) γ₀ x a b = 0) ∧
      (γ₀ 0 (Sum.inl 0) ≠ 0) ∧
      (∀ x a, PowerSeries.coeff 0 (γ x a) = γ₀ x a) ∧
      (∀ x a b, fedosovCurvature (stdFormalExpMap (Fin 1 ⊕ Fin 1))
        (fun _ i j ↦ C (darbouxPoisson 1 i j)) γ x a b = 0) := by
  let I2 := Fin 1 ⊕ Fin 1
  let i0 : I2 := Sum.inl 0
  let i1 : I2 := Sum.inr 0
  have hI2 : ∀ i : I2, i = i0 ∨ i = i1 := fun i ↦ by
    rcases i with a | a <;>
      [exact Or.inl (congrArg Sum.inl (Subsingleton.elim a 0));
       exact Or.inr (congrArg Sum.inr (Subsingleton.elim a 0))]
  have hJ : ∀ x : I2 → ℝ, fiberJacobian (stdFormalExpMap I2) x = 1 := fun x ↦ by
    apply Matrix.ext; intro a b
    rw [fiberJacobian_apply, stdFormalExpMap_series, map_add, pderiv_C, zero_add, pderiv_X,
      Pi.single_apply, Matrix.one_apply, eq_comm]
  have hJinv : ∀ x : I2 → ℝ, fiberJacobianInv (stdFormalExpMap I2) x = 1 := fun x ↦ by
    calc fiberJacobianInv (stdFormalExpMap I2) x
        = fiberJacobianInv (stdFormalExpMap I2) x * fiberJacobian (stdFormalExpMap I2) x := by
          rw [hJ, Matrix.mul_one]
      _ = 1 := fiberJacobianInv_mul (stdFormalExpMap I2) x
  have hpres : ∀ x i j, pullbackBivector (stdFormalExpMap I2) (fun _ ↦ darbouxPoisson 1) x i j =
      C (darbouxPoisson 1 i j) := fun x i j ↦ by
    rw [pullbackBivector_def]; simp [hJinv, Matrix.one_apply, smoothPullback_const]
  have hπ_skew : ∀ i j : I2, darbouxPoisson 1 j i = -darbouxPoisson 1 i j :=
    fun i j ↦ darbouxPoisson_skew 1 j i
  have hω_skew : ∀ i j : I2, (-darbouxPoisson 1 j i) = -(-darbouxPoisson 1 i j) :=
    fun i j ↦ by rw [hπ_skew i j]
  have h01 : darbouxPoisson 1 i0 i1 = 1 := rfl
  have h10 : darbouxPoisson 1 i1 i0 = -1 := rfl
  have hinv : ∀ i j : I2,
      ∑ k : I2, darbouxPoisson 1 i k * (-darbouxPoisson 1 k j) = if i = j then 1 else 0 :=
    fun i j ↦ by
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      rcases hI2 i with rfl | rfl <;> rcases hI2 j with rfl | rfl <;>
        simp [h01, h10, i0, i1]
  let σ₀ : (I2 → ℝ) → MvPowerSeries I2 ℝ := fun _ ↦ X i0 ^ 2
  have hσ₀ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ₀ x)) := fun _ ↦ contDiff_const
  let γ₀ : (I2 → ℝ) → I2 → MvPowerSeries I2 ℝ :=
    fun x a ↦ grothendieckConn (stdFormalExpMap I2) σ₀ x a
  have hγ₀_sm : ∀ a α, ContDiff ℝ ⊤ (fun x ↦ coeff α (γ₀ x a)) :=
    fun a α ↦ smooth_coeff_grothendieckConn (stdFormalExpMap I2) hσ₀ a α
  have hγ₀_cl : ∀ x a b, grothendieckConnOneForm (stdFormalExpMap I2) γ₀ x a b = 0 :=
    fun x a b ↦ grothendieckConnOneForm_exact (stdFormalExpMap I2) hσ₀ x a b
  have hγ₀_ne : γ₀ 0 i0 ≠ 0 := by
    intro h0
    have hbd0 : baseDeriv i0 σ₀ 0 = 0 := by
      ext α; rw [coeff_baseDeriv, coeff_zero]; simp [σ₀]
    have hp : pderiv (R := ℝ) i0 (X i0 ^ 2 : MvPowerSeries I2 ℝ) = C (2 : ℝ) * X i0 := by
      rw [sq, Derivation.leibniz]; simp [smul_eq_mul, map_ofNat]; ring
    have hR0 : ∀ j : I2, grothendieckR (stdFormalExpMap I2) 0 i0 j =
        if j = i0 then -1 else 0 := fun j ↦ by
      rw [grothendieckR_apply, hJinv]
      have hbd_s : ∀ k : I2, baseDeriv i0 (fun x' ↦ (stdFormalExpMap I2).series x' k) 0 =
          if k = i0 then 1 else 0 := fun k ↦ by
        ext α; rw [coeff_baseDeriv]
        have hfn : (fun x' : I2 → ℝ ↦ coeff α ((stdFormalExpMap I2).series x' k)) =
            fun x' ↦ (if α = 0 then x' k else 0) + coeff α (X k) := by
          ext x'; simp [stdFormalExpMap_series, coeff_C]
        rw [hfn]
        have h1 : HasFDerivAt (fun x' : I2 → ℝ ↦ if α = 0 then x' k else 0)
            (if α = 0 then ContinuousLinearMap.proj (R := ℝ) k else 0) 0 := by
          split_ifs
          · exact hasFDerivAt_apply k 0
          · exact hasFDerivAt_const _ 0
        rw [(h1.fun_add (hasFDerivAt_const (coeff α (X k : MvPowerSeries I2 ℝ)) 0)).fderiv]
        simp only [add_zero]
        by_cases hα : α = 0 <;> by_cases hkl : k = i0 <;> simp [hα, hkl, coeff_one]
      simp only [Matrix.one_apply, hbd_s]
      rcases hI2 j with rfl | rfl <;>
        rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] <;>
        simp [i0, i1]
    have hval : γ₀ 0 i0 = -(C (2 : ℝ) * X i0) := by
      rw [show γ₀ 0 i0 = grothendieckConn (stdFormalExpMap I2) σ₀ 0 i0 from rfl,
        grothendieckConn_apply, hbd0, zero_add]
      simp only [hR0, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, σ₀, hp]
    rw [hval] at h0
    have hc := congrArg (coeff (Finsupp.single i0 1)) h0
    simp at hc
  obtain ⟨γ, _, hγ_0, _, hγ_curv, _⟩ :=
    exists_flat_modifiedDeformedConn_of_closed_zero (stdFormalExpMap I2) hπ_skew hω_skew hinv hpres
      hγ₀_sm hγ₀_cl
  exact ⟨γ₀, γ, hγ₀_sm, hγ₀_cl, hγ₀_ne, hγ_0, hγ_curv⟩

end FedosovExistence

end Papers.arxiv_1912_08742
