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

public import Papers.arxiv_1912_08742.GrothendieckCohomology

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.Finsupp.WellFounded

/-!
# Degree-2 Poincaré Lemma for the Classical Grothendieck Connection

Formalization of the exterior covariant derivative `d_G` on formal-power-series-valued `2`-forms
and the degree-`2` Poincaré lemma (`H^2_{D_G}(\Omega^\bullet(M, \Hat{\Sym}(T^*M))) = 0`) used in
Moshayedi and Musio (`arXiv:1912.08742v2`, Section 3.4, lines `1628–1632`).

## Main declarations

- `grothendieckConnTwoForm`, `grothendieckConnTwoForm_def`, `grothendieckConnTwoForm_exact`.
- `exists_grothendieckConn_eq_of_closed_twoForm`: every smooth `d_G`-closed `2`-form is `d_G`-exact.

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`), Section 3.4 (lines `1628–1632`,
triviality of `H^2_{D_G}`). Formalization notes: none.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open MvPowerSeries

section DegreeTwoPoincare
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exterior covariant derivative `d_G` on formal-power-series-valued 2-forms. -/
@[expose] def grothendieckConnTwoForm (φ : FormalExpMap ι)
    (ω : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ) (x : ι → ℝ) (a b c : ι) : MvPowerSeries ι ℝ :=
  grothendieckConn φ (fun y ↦ ω y b c) x a +
    grothendieckConn φ (fun y ↦ ω y c a) x b +
    grothendieckConn φ (fun y ↦ ω y a b) x c

theorem grothendieckConnTwoForm_def (φ : FormalExpMap ι)
    (ω : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ) (x : ι → ℝ) (a b c : ι) :
    grothendieckConnTwoForm φ ω x a b c =
      grothendieckConn φ (fun y ↦ ω y b c) x a +
        grothendieckConn φ (fun y ↦ ω y c a) x b +
        grothendieckConn φ (fun y ↦ ω y a b) x c := rfl

private lemma grothendieckConn_sub' {φ : FormalExpMap ι}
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

/-- Exact 2-forms `d_G θ` are `d_G`-closed (`d_G (d_G θ) = 0`). -/
theorem grothendieckConnTwoForm_exact (φ : FormalExpMap ι)
    {θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ}
    (hθ : ∀ a α, ContDiff ℝ ⊤ (fun x ↦ coeff α (θ x a)))
    (x : ι → ℝ) (a b c : ι) :
    grothendieckConnTwoForm φ (grothendieckConnOneForm φ θ) x a b c = 0 := by
  rw [grothendieckConnTwoForm_def]
  have hd : ∀ u v y, grothendieckConnOneForm φ θ y u v =
      grothendieckConn φ (fun z ↦ θ z v) y u - grothendieckConn φ (fun z ↦ θ z u) y v :=
    fun u v y ↦ rfl
  simp_rw [hd]
  have hs : ∀ u v : ι, ∀ α,
      DifferentiableAt ℝ (fun y ↦ coeff α (grothendieckConn φ (fun z ↦ θ z v) y u)) x :=
    fun u v α ↦ (smooth_coeff_grothendieckConn φ (hθ v) u α).differentiable (by simp) x
  rw [grothendieckConn_sub' (hs b c) (hs c b),
    grothendieckConn_sub' (hs c a) (hs a c),
    grothendieckConn_sub' (hs a b) (hs b a),
    grothendieckConn_comm φ (hθ c) x a b,
    grothendieckConn_comm φ (hθ a) x b c,
    grothendieckConn_comm φ (hθ b) x c a]
  abel

private def tildeR' (φ : FormalExpMap ι) (x : ι → ℝ) (a j : ι) : MvPowerSeries ι ℝ :=
  grothendieckR φ x a j - C (if j = a then -1 else 0)

private lemma constantCoeff_tildeR' (φ : FormalExpMap ι) (x : ι → ℝ) (a j : ι) :
    constantCoeff (tildeR' φ x a j) = 0 := by
  simp [tildeR', constantCoeff_grothendieckR]

private def grothendieckPerturb' (φ : FormalExpMap ι) (σ : (ι → ℝ) → MvPowerSeries ι ℝ)
    (x : ι → ℝ) (a : ι) : MvPowerSeries ι ℝ :=
  baseDeriv a σ x + ∑ j : ι, tildeR' φ x a j * pderiv (R := ℝ) j (σ x)

private lemma grothendieckConn_eq_perturb_sub_pderiv' (φ : FormalExpMap ι)
    (σ : (ι → ℝ) → MvPowerSeries ι ℝ) (x : ι → ℝ) (a : ι) :
    grothendieckConn φ σ x a = grothendieckPerturb' φ σ x a - pderiv (R := ℝ) a (σ x) := by
  rw [grothendieckConn_apply, grothendieckPerturb']
  have hr : ∀ j : ι, grothendieckR φ x a j = tildeR' φ x a j + C (if j = a then -1 else 0) :=
    fun j ↦ by simp [tildeR']
  simp_rw [hr, add_mul, Finset.sum_add_distrib]
  have hdelta : (∑ j : ι, C (if j = a then (-1 : ℝ) else 0) * pderiv (R := ℝ) j (σ x)) =
      -pderiv (R := ℝ) a (σ x) := by
    rw [Finset.sum_eq_single a (fun j _ hja ↦ by simp [hja]) (fun ha ↦ by simp at ha)]; simp
  rw [hdelta]; abel

private lemma coeff_grothendieckPerturb_congr_of_le' (φ : FormalExpMap ι)
    {σ₁ σ₂ : (ι → ℝ) → MvPowerSeries ι ℝ} {δ : ι →₀ ℕ}
    (heq : ∀ γ : ι →₀ ℕ, γ.degree ≤ δ.degree → ∀ y, coeff γ (σ₁ y) = coeff γ (σ₂ y))
    (x : ι → ℝ) (a : ι) :
    coeff δ (grothendieckPerturb' φ σ₁ x a) = coeff δ (grothendieckPerturb' φ σ₂ x a) := by
  simp only [grothendieckPerturb', map_add, map_sum, coeff_baseDeriv,
    show (fun x' ↦ coeff δ (σ₁ x')) = fun x' ↦ coeff δ (σ₂ x') from funext (heq δ le_rfl)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hp1 : p.1 = 0
  · rw [hp1, coeff_zero_eq_constantCoeff_apply, constantCoeff_tildeR', zero_mul, zero_mul]
  · have hdeg : (p.2 + Finsupp.single j 1).degree ≤ δ.degree := by
      have hp_deg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
      have hp1_pos : 1 ≤ p.1.degree :=
        Nat.pos_of_ne_zero fun h0 ↦ hp1 ((Finsupp.degree_eq_zero_iff _).mp h0)
      rw [map_add] at hp_deg; rw [map_add, Finsupp.degree_single]; omega
    simp only [coeff_pderiv, heq _ hdeg x]

private def fiberPoincareTwoForm (η : ι → ι → MvPowerSeries ι ℝ) (b : ι) :
    MvPowerSeries ι ℝ := fun α ↦
  if α = 0 then 0
  else ((α.degree : ℝ) + 1)⁻¹ * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a b)

omit [Fintype ι] in
@[simp] private lemma coeff_fiberPoincareTwoForm (η : ι → ι → MvPowerSeries ι ℝ)
    (b : ι) (α : ι →₀ ℕ) :
    coeff α (fiberPoincareTwoForm η b) = if α = 0 then 0 else
      ((α.degree : ℝ) + 1)⁻¹ * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a b) := rfl

omit [Fintype ι] in
private lemma coeff_pderiv_fiberPoincareTwoForm {η : ι → ι → MvPowerSeries ι ℝ}
    (hskew : ∀ u v, η v u = -η u v) (β : ι →₀ ℕ) (b c : ι) :
    coeff β (pderiv (R := ℝ) b (fiberPoincareTwoForm η c) -
        pderiv (R := ℝ) c (fiberPoincareTwoForm η b)) =
      coeff β (η b c) - ((β.degree : ℝ) + 2)⁻¹ * ∑ a ∈ β.support,
        coeff (β - Finsupp.single a 1)
          (pderiv (R := ℝ) a (η b c) + pderiv (R := ℝ) b (η c a) + pderiv (R := ℝ) c (η a b)) := by
  have hterm : ∀ u v : ι, ((β.degree : ℝ) + 2) *
      coeff β (pderiv (R := ℝ) u (fiberPoincareTwoForm η v)) =
      coeff β (η u v) +
        ∑ a ∈ β.support, coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) u (η a v)) :=
    fun u v ↦ by
      let α : ι →₀ ℕ := β + Finsupp.single u 1
      have hα0 : α ≠ 0 := fun h ↦ by simpa [α] using DFunLike.congr_fun h u
      have hαdeg : (α.degree : ℝ) + 1 = (β.degree : ℝ) + 2 := by
        rw [show α.degree = β.degree + 1 by simp [α, map_add, Finsupp.degree_single]]
        push_cast; ring
      have hsupp : α.support = insert u (β.support.erase u) := by
        ext a; by_cases hau : a = u <;> simp [α, hau, Finsupp.mem_support_iff]
      have h_euler : coeff β (η u v) + (β u : ℝ) * coeff β (η u v) +
          ∑ a ∈ β.support.erase u, ((β u : ℝ) + 1) * coeff (α - Finsupp.single a 1) (η a v) =
          coeff β (η u v) + ∑ a ∈ β.support,
            coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) u (η a v)) := by
        have h_erase : ∀ a ∈ β.support.erase u,
            ((β u : ℝ) + 1) * coeff (α - Finsupp.single a 1) (η a v) =
            coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) u (η a v)) := fun a ha ↦ by
          have hau : a ≠ u := Finset.ne_of_mem_erase ha
          have hsub : α - Finsupp.single a 1 = (β - Finsupp.single a 1) + Finsupp.single u 1 := by
            ext k; by_cases hka : k = a
            · subst hka; simp [α, hau.symm]
            · by_cases hku : k = u <;> simp [α, hau, Ne.symm hka, hku]
          rw [coeff_pderiv, hsub, show ((β - Finsupp.single a 1 : ι →₀ ℕ) u) = β u by simp [hau],
            mul_comm]
        rw [Finset.sum_congr rfl h_erase]
        by_cases hu : u ∈ β.support
        · have hu_ne := Finsupp.mem_support_iff.mp hu
          have hself : coeff (β - Finsupp.single u 1) (pderiv (R := ℝ) u (η u v)) =
              (β u : ℝ) * coeff β (η u v) := by
            rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hu_ne, Finsupp.coe_tsub,
              Pi.sub_apply, Finsupp.single_eq_same,
              Nat.cast_sub (Nat.pos_of_ne_zero hu_ne)]; ring
          rw [← Finset.add_sum_erase _ _ hu, hself]; ring
        · rw [Finsupp.notMem_support_iff.mp hu, Nat.cast_zero, zero_mul, add_zero,
            Finset.erase_eq_of_notMem hu]
      have hpos : ((β.degree : ℝ) + 2) ≠ 0 := by positivity
      rw [coeff_pderiv, show β + Finsupp.single u 1 = α from rfl, coeff_fiberPoincareTwoForm]
      simp only [hα0, ↓reduceIte, hαdeg]
      have hcancel : ((β.degree : ℝ) + 2) * (((β.degree : ℝ) + 2)⁻¹ *
          (∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a v)) * ((β u : ℝ) + 1)) =
          ((β u : ℝ) + 1) * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a v) := by
        field_simp [hpos]
      rw [hcancel, hsupp, Finset.sum_insert (Finset.notMem_erase u _), mul_add, Finset.mul_sum,
        show α - Finsupp.single u 1 = β by ext k; simp [α]]
      linarith [h_euler]
  have hpos : ((β.degree : ℝ) + 2) ≠ 0 := by positivity
  have heuler_bc : ∑ a ∈ β.support, coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) a (η b c)) =
      (β.degree : ℝ) * coeff β (η b c) := by
    have h1 : ∀ a ∈ β.support, coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) a (η b c)) =
        (β a : ℝ) * coeff β (η b c) := fun a ha ↦ by
      have hne := Finsupp.mem_support_iff.mp ha
      rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hne, Finsupp.coe_tsub, Pi.sub_apply,
        Finsupp.single_eq_same, Nat.cast_sub (Nat.pos_of_ne_zero hne)]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]
  have hdiff_id : (∑ a ∈ β.support, coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) b (η a c))) -
      (∑ a ∈ β.support, coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) c (η a b))) =
      (β.degree : ℝ) * coeff β (η b c) - ∑ a ∈ β.support, coeff (β - Finsupp.single a 1)
        (pderiv (R := ℝ) a (η b c) + pderiv (R := ℝ) b (η c a) + pderiv (R := ℝ) c (η a b)) := by
    rw [← heuler_bc, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hskew a c]; simp only [map_add, map_neg]; ring
  apply mul_left_cancel₀ hpos
  have hc_bc : coeff β (η c b) = -coeff β (η b c) := by rw [hskew b c, map_neg]
  rw [map_sub, mul_sub, hterm b c, hterm c b, hc_bc]
  have hlhs : (coeff β (η b c) + ∑ a ∈ β.support,
        coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) b (η a c))) -
      (-coeff β (η b c) + ∑ a ∈ β.support,
        coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) c (η a b))) =
      2 * coeff β (η b c) +
        ((∑ a ∈ β.support, coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) b (η a c))) -
          (∑ a ∈ β.support, coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) c (η a b)))) := by
    ring
  rw [hlhs, hdiff_id, mul_sub, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]; ring

private def poincareTwoApprox (φ : FormalExpMap ι)
    (ω : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ) :
    ℕ → (ι → ℝ) → ι → MvPowerSeries ι ℝ
  | 0 => fun _ _ ↦ 0
  | N + 1 => fun x b ↦ fiberPoincareTwoForm (fun a c ↦
      grothendieckPerturb' φ (fun y ↦ poincareTwoApprox φ ω N y c) x a -
      grothendieckPerturb' φ (fun y ↦ poincareTwoApprox φ ω N y a) x c - ω x a c) b

omit [DecidableEq ι] in
private lemma contDiff_coeff_mul_two {A B : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hA : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (A x)))
    (hB : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (B x))) (α : ι →₀ ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ coeff α (A x * B x)) := by
  classical
  simp_rw [coeff_mul]
  exact ContDiff.sum fun p _ ↦ (hA p.1).mul (hB p.2)

private lemma smooth_coeff_poincareTwoApprox (φ : FormalExpMap ι)
    {ω : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ}
    (hω : ∀ a b α, ContDiff ℝ ⊤ (fun x ↦ coeff α (ω x a b))) (N : ℕ) :
    ∀ b α, ContDiff ℝ ⊤ (fun x ↦ coeff α (poincareTwoApprox φ ω N x b)) := by
  induction N with
  | zero => intro b α; simp [poincareTwoApprox, contDiff_const]
  | succ N ih =>
    have htr : ∀ a j α, ContDiff ℝ ⊤ (fun x ↦ coeff α (tildeR' φ x a j)) := fun a j α ↦ by
      simp only [tildeR', map_sub]; exact (smooth_coeff_grothendieckR φ a j α).sub contDiff_const
    have hpert : ∀ a c β, ContDiff ℝ ⊤
        (fun x ↦ coeff β (grothendieckPerturb' φ (fun y ↦ poincareTwoApprox φ ω N y c) x a)) :=
      fun a c β ↦ by
        simp only [grothendieckPerturb', map_add, map_sum, coeff_baseDeriv]
        refine (contDiff_iterBaseDeriv [a] (ih c β)).add (ContDiff.sum fun j _ ↦
          contDiff_coeff_mul_two (htr a j) (fun γ ↦ ?_) β)
        simp only [coeff_pderiv]; exact (ih c (γ + Finsupp.single j 1)).mul contDiff_const
    intro b α; by_cases hα : α = 0
    · subst hα
      rw [show (fun x ↦ coeff (0 : ι →₀ ℕ) (poincareTwoApprox φ ω (N + 1) x b)) = fun _ ↦ 0 by
        ext x; simp [poincareTwoApprox]]; exact contDiff_const
    · rw [show (fun x ↦ coeff α (poincareTwoApprox φ ω (N + 1) x b)) = fun x ↦
          ((α.degree : ℝ) + 1)⁻¹ * ∑ a ∈ α.support,
            (coeff (α - Finsupp.single a 1)
              (grothendieckPerturb' φ (fun y ↦ poincareTwoApprox φ ω N y b) x a) -
             coeff (α - Finsupp.single a 1)
              (grothendieckPerturb' φ (fun y ↦ poincareTwoApprox φ ω N y a) x b) -
             coeff (α - Finsupp.single a 1) (ω x a b)) by
          ext x; simp [poincareTwoApprox, hα]]
      exact contDiff_const.mul (ContDiff.sum fun a _ ↦
        ((hpert a b _).sub (hpert b a _)).sub (hω a b _))

private lemma poincareTwoApprox_eq_succ (φ : FormalExpMap ι)
    (ω : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ) :
    ∀ (N : ℕ) {α : ι →₀ ℕ}, α.degree ≤ N → ∀ x b,
      coeff α (poincareTwoApprox φ ω (N + 1) x b) = coeff α (poincareTwoApprox φ ω N x b) := by
  intro N; induction N with
  | zero =>
    intro α hα x b
    obtain rfl : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (Nat.eq_zero_of_le_zero hα)
    simp [poincareTwoApprox]
  | succ N ih =>
    intro α hα x b; by_cases hα0 : α = 0
    · subst hα0; simp [poincareTwoApprox]
    · rw [poincareTwoApprox, coeff_fiberPoincareTwoForm]
      conv_rhs => rw [poincareTwoApprox, coeff_fiberPoincareTwoForm]
      simp only [hα0, ↓reduceIte, map_sub]; congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hdeg : (α - Finsupp.single a 1).degree ≤ N := by
        have hd := congrArg Finsupp.degree
          (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp ha))
        rw [map_add, Finsupp.degree_single] at hd; omega
      have h1 := coeff_grothendieckPerturb_congr_of_le' φ
        (fun γ hγ y ↦ ih (hγ.trans hdeg) y b) x a
      have h2 := coeff_grothendieckPerturb_congr_of_le' φ
        (fun γ hγ y ↦ ih (hγ.trans hdeg) y a) x b
      rw [h1, h2]

private lemma poincareTwoApprox_stabilizes (φ : FormalExpMap ι)
    (ω : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ) {N M : ℕ} (hNM : N ≤ M) {α : ι →₀ ℕ}
    (hα : α.degree ≤ N) (x : ι → ℝ) (b : ι) :
    coeff α (poincareTwoApprox φ ω M x b) = coeff α (poincareTwoApprox φ ω N x b) := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ k hNk ih => rw [poincareTwoApprox_eq_succ φ ω k (hα.trans hNk) x b, ih]

/-- Degree-2 Poincaré lemma for `D_G`: smooth `d_G`-closed 2-forms are `d_G`-exact. -/
theorem exists_grothendieckConn_eq_of_closed_twoForm (φ : FormalExpMap ι)
    {ω : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ}
    (hω_smooth : ∀ a b α, ContDiff ℝ ⊤ (fun x ↦ coeff α (ω x a b)))
    (hω_skew : ∀ x a b, ω x b a = -ω x a b)
    (hω_closed : ∀ x a b c, grothendieckConnTwoForm φ ω x a b c = 0) :
    ∃ θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ,
      (∀ a α, ContDiff ℝ ⊤ (fun x ↦ coeff α (θ x a))) ∧
      (∀ x a, constantCoeff (θ x a) = 0) ∧
      (∀ x a b, grothendieckConnOneForm φ θ x a b = ω x a b) := by
  let θ : (ι → ℝ) → ι → MvPowerSeries ι ℝ := fun x b α ↦
    coeff α (poincareTwoApprox φ ω α.degree x b)
  have hθ_smooth : ∀ a α, ContDiff ℝ ⊤ (fun x ↦ coeff α (θ x a)) := fun a α ↦
    smooth_coeff_poincareTwoApprox φ hω_smooth α.degree a α
  have hθ_cc : ∀ x a, constantCoeff (θ x a) = 0 := fun x a ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (poincareTwoApprox φ ω 0 x a) = 0; simp [poincareTwoApprox]
  have hθ_approx : ∀ (N : ℕ) {γ : ι →₀ ℕ}, γ.degree ≤ N → ∀ y b,
      coeff γ (θ y b) = coeff γ (poincareTwoApprox φ ω N y b) :=
    fun N _ hγ y b ↦ (poincareTwoApprox_stabilizes φ ω hγ le_rfl y b).symm
  have hfp : ∀ x b, θ x b = fiberPoincareTwoForm (fun a c ↦
      grothendieckPerturb' φ (fun y ↦ θ y c) x a -
      grothendieckPerturb' φ (fun y ↦ θ y a) x c - ω x a c) b := fun x b ↦ by
    ext α; by_cases hα0 : α = 0
    · subst hα0; rw [coeff_fiberPoincareTwoForm]; simpa using hθ_cc x b
    · obtain ⟨N, hN⟩ : ∃ N, α.degree = N + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hα0 ((Finsupp.degree_eq_zero_iff α).mp h0)
      change coeff α (poincareTwoApprox φ ω α.degree x b) = _
      rw [hN]; rw [poincareTwoApprox, coeff_fiberPoincareTwoForm]
      conv_rhs => rw [coeff_fiberPoincareTwoForm]
      simp only [hα0, ↓reduceIte, map_sub]; congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hdeg : (α - Finsupp.single a 1).degree ≤ N := by
        have hd := congrArg Finsupp.degree
          (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp ha))
        rw [map_add, Finsupp.degree_single] at hd; omega
      have h1 := coeff_grothendieckPerturb_congr_of_le' φ
        (fun γ hγ y ↦ (hθ_approx N (hγ.trans hdeg) y b).symm) x a
      have h2 := coeff_grothendieckPerturb_congr_of_le' φ
        (fun γ hγ y ↦ (hθ_approx N (hγ.trans hdeg) y a).symm) x b
      rw [h1, h2]
  let r : (ι → ℝ) → ι → ι → MvPowerSeries ι ℝ :=
    fun x b c ↦ grothendieckConnOneForm φ θ x b c - ω x b c
  have hr_closed : ∀ x a b c, grothendieckConnTwoForm φ r x a b c = 0 := fun x a b c ↦ by
    have hex := grothendieckConnTwoForm_exact φ hθ_smooth x a b c
    have hcl := hω_closed x a b c
    have hda : ∀ u v : ι, ∀ α,
        DifferentiableAt ℝ (fun y ↦ coeff α (grothendieckConnOneForm φ θ y u v)) x :=
      fun u v α ↦ by
        simp only [grothendieckConnOneForm_def, map_sub]
        exact ((smooth_coeff_grothendieckConn φ (hθ_smooth v) u α).differentiable (by simp)
          x).sub ((smooth_coeff_grothendieckConn φ (hθ_smooth u) v α).differentiable (by simp) x)
    rw [grothendieckConnTwoForm_def] at hex hcl ⊢
    dsimp only [r]
    rw [grothendieckConn_sub' (hda b c) fun α ↦ (hω_smooth b c α).differentiable (by simp) x,
      grothendieckConn_sub' (hda c a) fun α ↦ (hω_smooth c a α).differentiable (by simp) x,
      grothendieckConn_sub' (hda a b) fun α ↦ (hω_smooth a b α).differentiable (by simp) x]
    linear_combination hex - hcl
  have hr_zero : ∀ N : ℕ, ∀ β : ι →₀ ℕ, β.degree = N → ∀ x b c, coeff β (r x b c) = 0 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro β hβ x b c
      let η : ι → ι → MvPowerSeries ι ℝ := fun u v ↦
        grothendieckPerturb' φ (fun y ↦ θ y v) x u -
        grothendieckPerturb' φ (fun y ↦ θ y u) x v - ω x u v
      have hη_skew : ∀ u v, η v u = -η u v := fun u v ↦ by
        dsimp only [η]; rw [hω_skew x u v]; ring
      have hr_eq : ∀ u v : ι, r x u v = η u v - (pderiv (R := ℝ) u (θ x v) -
          pderiv (R := ℝ) v (θ x u)) := fun u v ↦ by
        simp only [r, η, grothendieckConnOneForm_def, grothendieckConn_eq_perturb_sub_pderiv']
        abel
      have hr_coeff : coeff β (r x b c) = ((β.degree : ℝ) + 2)⁻¹ * ∑ a ∈ β.support,
          coeff (β - Finsupp.single a 1)
            (pderiv (R := ℝ) a (r x b c) + pderiv (R := ℝ) b (r x c a) +
              pderiv (R := ℝ) c (r x a b)) := by
        have hcurl : ∀ a : ι,
            pderiv (R := ℝ) a (η b c) + pderiv (R := ℝ) b (η c a) + pderiv (R := ℝ) c (η a b) =
            pderiv (R := ℝ) a (r x b c) + pderiv (R := ℝ) b (r x c a) +
              pderiv (R := ℝ) c (r x a b) := fun a ↦ by
          simp only [hr_eq b c, hr_eq c a, hr_eq a b, map_sub,
            pderiv_comm a b, pderiv_comm b c, pderiv_comm c a]
          abel
        calc coeff β (r x b c)
            = coeff β (η b c) - coeff β (pderiv (R := ℝ) b (fiberPoincareTwoForm η c) -
                pderiv (R := ℝ) c (fiberPoincareTwoForm η b)) := by
              rw [hr_eq b c, map_sub, ← hfp x b, ← hfp x c]
          _ = _ := by
              rw [coeff_pderiv_fiberPoincareTwoForm hη_skew]; simp_rw [hcurl]; ring
      rw [hr_coeff]
      suffices hsum : (∑ a ∈ β.support, coeff (β - Finsupp.single a 1)
          (pderiv (R := ℝ) a (r x b c) + pderiv (R := ℝ) b (r x c a) +
            pderiv (R := ℝ) c (r x a b))) = 0 by rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      let δ := β - Finsupp.single a 1
      have hδ_lt : δ.degree < N := by
        have hd := congrArg Finsupp.degree
          (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp ha))
        dsimp only [δ]; rw [map_add, Finsupp.degree_single] at hd; omega
      have hcl := hr_closed x a b c
      rw [grothendieckConnTwoForm_def, grothendieckConn_eq_perturb_sub_pderiv',
        grothendieckConn_eq_perturb_sub_pderiv', grothendieckConn_eq_perturb_sub_pderiv'] at hcl
      have hp_eq : pderiv (R := ℝ) a (r x b c) + pderiv (R := ℝ) b (r x c a) +
          pderiv (R := ℝ) c (r x a b) =
          grothendieckPerturb' φ (fun y ↦ r y b c) x a +
            grothendieckPerturb' φ (fun y ↦ r y c a) x b +
            grothendieckPerturb' φ (fun y ↦ r y a b) x c :=
        eq_of_sub_eq_zero (by linear_combination -hcl)
      have hpert0 : ∀ u v w : ι, coeff δ (grothendieckPerturb' φ (fun y ↦ r y u v) x w) = 0 :=
        fun u v w ↦ by
          rw [coeff_grothendieckPerturb_congr_of_le' φ (σ₁ := fun y ↦ r y u v) (σ₂ := fun _ ↦ 0)
              (fun γ hγ y ↦ ih γ.degree (hγ.trans_lt hδ_lt) γ rfl y u v) x w,
            show grothendieckPerturb' φ (fun _ ↦ 0) x w = 0 by
              have hb0 : baseDeriv w (fun _ : ι → ℝ ↦ (0 : MvPowerSeries ι ℝ)) x = 0 := by
                ext γ; simp [coeff_baseDeriv]
              simp [grothendieckPerturb', hb0], map_zero]
      rw [hp_eq, map_add, map_add, hpert0 b c a, hpert0 c a b, hpert0 a b c, add_zero, add_zero]
  refine ⟨θ, hθ_smooth, hθ_cc, fun x a b ↦ sub_eq_zero.mp ?_⟩
  ext β; exact hr_zero β.degree β rfl x a b

end DegreeTwoPoincare

end Papers.arxiv_1912_08742
