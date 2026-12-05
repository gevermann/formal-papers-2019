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

public import Papers.arxiv_1912_08742.StarProduct

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Finsupp.WellFounded

/-!
# Moyal–Hamiltonian Representation and Derivation Laws for `deformedConn`

Formalization of symplectic compatibility `[R_l, π₀] = 0`, the local fiber Hamiltonian `H_l`,
the Moyal–Hamiltonian generator identity `A_n(R_l, π₀)(σ) = [2 H_l, σ]_{⋆, n+1}`, the Leibniz
derivation law for `\mathcal{D}_G` on `symplecticStar`, and the two-Hamiltonian bracket identity
relating `[2H_a, 2H_b]_⋆` to `-ħ^2 F^{\mathrm{raw}}_{ab}`, from Moshayedi and Musio
(`arXiv:1912.08742v2`, Sections 3.2–3.3).

## Main declarations

- **Symplectic compatibility & local Hamiltonians**: `symplectic_comm_grothendieckR`,
  `symplecticHamiltonian`, `smooth_coeff_symplecticHamiltonian`,
  `pderiv_symplecticHamiltonian`, `sum_pi_pderiv_symplecticHamiltonian`.
- **Moyal–Hamiltonian & derivation laws**: `deformedConnTerm_eq_starBracketCoeff`,
  `baseDerivPS_symplecticStar_const`, `X_mul_deformedConn_eq_const`, `deformedConn_star_const`,
  `starBracket_hamiltonian_const`.

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`), Sections 3.2–3.3
(Eqs. `(91)`, `(93)`, and Section 3.4 Eq. `(97)`).

## Formalization notes

None for the Moyal–Hamiltonian identities in this module; see `BianchiIdentity.lean`,
`FedosovGlobalization.lean`, and `README.md` (`## Formalization Notes`) for the sign discrepancy
in Section 3.4 Eq. `(95)` implied by `deformedConn_comm_const`.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open MvPowerSeries

section SymplecticConnection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def closedFiberPoincare (η : ι → MvPowerSeries ι ℝ) : MvPowerSeries ι ℝ := fun α ↦
  if α = 0 then 0 else (α.degree : ℝ)⁻¹ * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a)

omit [Fintype ι] in
private lemma coeff_closedFiberPoincare (η : ι → MvPowerSeries ι ℝ) (α : ι →₀ ℕ) :
    coeff α (closedFiberPoincare η) =
      if α = 0 then 0
      else (α.degree : ℝ)⁻¹ * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a) :=
  rfl

omit [Fintype ι] in
private lemma pderiv_closedFiberPoincare {η : ι → MvPowerSeries ι ℝ}
    (hclosed : ∀ a b, pderiv (R := ℝ) a (η b) = pderiv (R := ℝ) b (η a)) (b : ι) :
    pderiv (R := ℝ) b (closedFiberPoincare η) = η b := by
  ext β
  let α : ι →₀ ℕ := β + Finsupp.single b 1
  have hα0 : α ≠ 0 := fun h ↦ by simpa [α] using DFunLike.congr_fun h b
  have hαdeg : (α.degree : ℝ) = (β.degree : ℝ) + 1 := by
    rw [show α.degree = β.degree + 1 by simp [α, map_add, Finsupp.degree_single]]; push_cast; rfl
  have hsupp : α.support = insert b (β.support.erase b) := by
    ext a; by_cases hab : a = b <;> simp [α, hab, Finsupp.mem_support_iff]
  have hpos : ((β.degree : ℝ) + 1) ≠ 0 := by positivity
  have heuler : ∀ (g : MvPowerSeries ι ℝ) (a : ι), a ∈ β.support →
      coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) a g) = coeff β g * (β a : ℝ) :=
    fun g a ha ↦ by
      have hne := Finsupp.mem_support_iff.mp ha
      rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hne]
      congr 1; simp [Finsupp.single_eq_same, Nat.cast_sub (Nat.pos_of_ne_zero hne)]
  have herase : ∀ a ∈ β.support.erase b,
      ((β b : ℝ) + 1) * coeff (α - Finsupp.single a 1) (η a) = (β a : ℝ) * coeff β (η b) := by
    intro a ha
    have hab : a ≠ b := Finset.ne_of_mem_erase ha
    have hmem : a ∈ β.support := Finset.mem_of_mem_erase ha
    have hsub : α - Finsupp.single a 1 = (β - Finsupp.single a 1) + Finsupp.single b 1 := by
      ext c; by_cases hca : c = a
      · subst hca; simp [α, hab.symm]
      · by_cases hcb : c = b <;> simp [α, hab, Ne.symm hca, hcb]
    have hp1 : ((β b : ℝ) + 1) * coeff (α - Finsupp.single a 1) (η a) =
        coeff (β - Finsupp.single a 1) (pderiv (R := ℝ) b (η a)) := by
      rw [coeff_pderiv, hsub, show ((β - Finsupp.single a 1 : ι →₀ ℕ) b) = β b by simp [hab],
        mul_comm]
    rw [hp1, ← hclosed a b, heuler (η b) a hmem]; ring
  rw [coeff_pderiv, show β + Finsupp.single b 1 = α from rfl, coeff_closedFiberPoincare]
  simp only [hα0, ↓reduceIte, hαdeg]
  have hsum_eq : ((β b : ℝ) + 1) * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a) =
      ((β.degree : ℝ) + 1) * coeff β (η b) := by
    rw [hsupp, Finset.sum_insert (Finset.notMem_erase b _), mul_add, Finset.mul_sum,
      show α - Finsupp.single b 1 = β by ext c; simp [α],
      Finset.sum_congr rfl herase, ← Finset.sum_mul]
    have hdeg_split : (β b : ℝ) + 1 + ∑ a ∈ β.support.erase b, (β a : ℝ) =
        (β.degree : ℝ) + 1 := by
      rw [Finsupp.degree_apply, Nat.cast_sum]
      by_cases hb : b ∈ β.support
      · rw [← Finset.add_sum_erase _ _ hb]; ring
      · rw [Finsupp.notMem_support_iff.mp hb, Nat.cast_zero, zero_add,
          Finset.erase_eq_of_notMem hb]; ring
    rw [← add_mul, hdeg_split]
  apply mul_left_cancel₀ hpos
  calc ((β.degree : ℝ) + 1) *
        (((β.degree : ℝ) + 1)⁻¹ *
          (∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a)) * ((β b : ℝ) + 1))
      = ((β b : ℝ) + 1) * ∑ a ∈ α.support, coeff (α - Finsupp.single a 1) (η a) := by
        field_simp [hpos]
    _ = ((β.degree : ℝ) + 1) * coeff β (η b) := hsum_eq

private lemma grothendieckConn_pderiv (φ : FormalExpMap ι) {σ : (ι → ℝ) → MvPowerSeries ι ℝ}
    (hσ : ∀ α, ContDiff ℝ ⊤ (fun x ↦ coeff α (σ x))) (x : ι → ℝ) (l r : ι) :
    grothendieckConn φ (fun y ↦ pderiv (R := ℝ) r (σ y)) x l =
      pderiv (R := ℝ) r (grothendieckConn φ σ x l) -
        ∑ m : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) * pderiv (R := ℝ) m (σ x) := by
  have hbase : baseDeriv l (fun y ↦ pderiv (R := ℝ) r (σ y)) x =
      pderiv (R := ℝ) r (baseDeriv l σ x) := by
    ext α; simp only [coeff_baseDeriv, coeff_pderiv]
    rw [fderiv_mul_const ((hσ (α + Finsupp.single r 1)).differentiable (by simp) x), smul_apply,
      smul_eq_mul, mul_comm]
  rw [grothendieckConn_apply, grothendieckConn_apply, hbase, map_add, map_sum]
  simp_rw [Derivation.leibniz, smul_eq_mul, pderiv_comm r _ (σ x)]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ j : ι, pderiv (R := ℝ) j (σ x) * pderiv (R := ℝ) r (grothendieckR φ x l j)) =
      ∑ m : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) * pderiv (R := ℝ) m (σ x) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1]; abel

private lemma grothendieckConn_sum {τ : Type*} (φ : FormalExpMap ι) (S : Finset τ)
    (F : τ → (ι → ℝ) → MvPowerSeries ι ℝ)
    (hF : ∀ t ∈ S, ∀ α, ContDiff ℝ ⊤ (fun y ↦ coeff α (F t y))) (x : ι → ℝ) (l : ι) :
    grothendieckConn φ (fun y ↦ ∑ t ∈ S, F t y) x l =
      ∑ t ∈ S, grothendieckConn φ (F t) x l := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    simpa using grothendieckConn_C φ 0 x l
  | insert t s ht ih =>
    simp_rw [Finset.sum_insert ht]
    have h1 : (fun y ↦ F t y + ∑ k ∈ s, F k y) = F t + fun y ↦ ∑ k ∈ s, F k y := rfl
    rw [h1, grothendieckConn_add φ
      (fun α ↦ (hF t (Finset.mem_insert_self t s) α).differentiable (by simp) x)
      (fun α ↦ by
        rw [show (fun y ↦ coeff α (∑ k ∈ s, F k y)) = fun y ↦ ∑ k ∈ s, coeff α (F k y) by
          ext y; simp]
        exact (ContDiff.sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk) α).differentiable
          (by simp) x), ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

/-- Symplectic compatibility `[R_l, π₀] = 0` for any constant skew-symmetric bivector `π₀`
preserved by `φ`. -/
theorem symplectic_comm_grothendieckR (φ : FormalExpMap ι) {π₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (x : ι → ℝ) (l u v : ι) :
    ∑ m : ι, C (π₀ u m) * pderiv (R := ℝ) m (grothendieckR φ x l v) =
      ∑ m : ι, C (π₀ v m) * pderiv (R := ℝ) m (grothendieckR φ x l u) := by
  have hJ : ∀ (y : ι → ℝ) (a b : ι), ∑ r : ι, ∑ s : ι,
      fiberJacobian φ y a r * fiberJacobian φ y b s * C (π₀ r s) = C (π₀ a b) := by
    intro y a b
    have hP : ∀ i j : ι, ∑ c : ι, ∑ d : ι,
        fiberJacobianInv φ y i c * fiberJacobianInv φ y j d * C (π₀ c d) =
          C (π₀ i j) := fun i j ↦ by
      simpa [pullbackBivector_def, smoothPullback_const] using hpres y i j
    calc (∑ r : ι, ∑ s : ι, fiberJacobian φ y a r * fiberJacobian φ y b s * C (π₀ r s))
        = ∑ r : ι, ∑ s : ι, fiberJacobian φ y a r * fiberJacobian φ y b s *
            ∑ c : ι, ∑ d : ι, fiberJacobianInv φ y r c * fiberJacobianInv φ y s d * C (π₀ c d) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [hP r s]
      _ = ∑ c : ι, ∑ d : ι,
            (∑ r : ι, fiberJacobian φ y a r * fiberJacobianInv φ y r c) *
            (∑ s : ι, fiberJacobian φ y b s * fiberJacobianInv φ y s d) * C (π₀ c d) := by
          have h1 : ∀ r s : ι,
              fiberJacobian φ y a r * fiberJacobian φ y b s *
                ∑ c : ι, ∑ d : ι,
                  fiberJacobianInv φ y r c * fiberJacobianInv φ y s d * C (π₀ c d) =
              ∑ c : ι, ∑ d : ι, fiberJacobian φ y a r * fiberJacobian φ y b s *
                (fiberJacobianInv φ y r c * fiberJacobianInv φ y s d * C (π₀ c d)) :=
            fun r s ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ h1 r s]
          have ha1 : ∀ r : ι, (∑ s : ι, ∑ c : ι, ∑ d : ι,
              fiberJacobian φ y a r * fiberJacobian φ y b s *
                (fiberJacobianInv φ y r c * fiberJacobianInv φ y s d * C (π₀ c d))) =
              ∑ c : ι, ∑ d : ι, ∑ s : ι, fiberJacobian φ y a r * fiberJacobian φ y b s *
                (fiberJacobianInv φ y r c * fiberJacobianInv φ y s d * C (π₀ c d)) := by
            intro r; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [Finset.sum_congr rfl fun r _ ↦ ha1 r, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
          symm
          calc (∑ r : ι, fiberJacobian φ y a r * fiberJacobianInv φ y r c) *
                (∑ s : ι, fiberJacobian φ y b s * fiberJacobianInv φ y s d) * C (π₀ c d)
              = ∑ r : ι, (fiberJacobian φ y a r * fiberJacobianInv φ y r c) *
                  (∑ s : ι, fiberJacobian φ y b s * fiberJacobianInv φ y s d) * C (π₀ c d) := by
                rw [Finset.sum_mul, Finset.sum_mul]
            _ = ∑ r : ι, ∑ s : ι, fiberJacobian φ y a r * fiberJacobian φ y b s *
                  (fiberJacobianInv φ y r c * fiberJacobianInv φ y s d * C (π₀ c d)) := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ c : ι, ∑ d : ι, (if a = c then (1 : MvPowerSeries ι ℝ) else 0) *
            (if b = d then (1 : MvPowerSeries ι ℝ) else 0) * C (π₀ c d) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          have h1 : (∑ r : ι, fiberJacobian φ y a r * fiberJacobianInv φ y r c) =
              if a = c then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg
              (fun M : Matrix ι ι _ ↦ M a c) (mul_fiberJacobianInv φ y)
          have h2 : (∑ s : ι, fiberJacobian φ y b s * fiberJacobianInv φ y s d) =
              if b = d then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg
              (fun M : Matrix ι ι _ ↦ M b d) (mul_fiberJacobianInv φ y)
          rw [h1, h2]
      _ = C (π₀ a b) := by
          rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca.symm]) (fun ha ↦ by simp at ha),
            Finset.sum_eq_single b (fun d _ hdb ↦ by simp [hdb.symm]) (fun hb ↦ by simp at hb)]
          simp
  have hdiffJ : ∀ a r α, ContDiff ℝ ⊤ (fun y ↦ coeff α (fiberJacobian φ y a r)) := fun a r α ↦ by
    simp only [fiberJacobian_apply, coeff_pderiv]
    exact ContDiff.mul (φ.smooth_coeff a (α + Finsupp.single r 1)) contDiff_const
  have hconnJ : ∀ a r, grothendieckConn φ (fun y ↦ fiberJacobian φ y a r) x l =
      -∑ m : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) * fiberJacobian φ x a m := fun a r ↦ by
    have h0 := grothendieckConn_pderiv φ (φ.smooth_coeff a) x l r
    rw [show grothendieckConn φ (fun z ↦ φ.series z a) x l = 0 from grothendieckConn_series φ a x l,
      map_zero, zero_sub] at h0
    simpa [fiberJacobian_apply] using h0
  have hab : ∀ a b : ι,
      -(∑ r : ι, ∑ s : ι, ∑ m : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) *
          fiberJacobian φ x a m * fiberJacobian φ x b s * C (π₀ r s)) -
      (∑ r : ι, ∑ s : ι, ∑ m : ι, fiberJacobian φ x a r *
          pderiv (R := ℝ) s (grothendieckR φ x l m) * fiberJacobian φ x b m * C (π₀ r s)) = 0 :=
    fun a b ↦ by
      have hconn_eq : grothendieckConn φ (fun y ↦ ∑ r : ι, ∑ s : ι,
          fiberJacobian φ y a r * fiberJacobian φ y b s * C (π₀ r s)) x l = 0 := by
        rw [show (fun y ↦ ∑ r : ι, ∑ s : ι, fiberJacobian φ y a r * fiberJacobian φ y b s *
            C (π₀ r s)) = fun _ ↦ C (π₀ a b) from funext fun y ↦ hJ y a b,
          grothendieckConn_C]
      have h_inner_cd : ∀ r s α, ContDiff ℝ ⊤ (fun y ↦
          coeff α (fiberJacobian φ y a r * fiberJacobian φ y b s * C (π₀ r s))) := fun r s α ↦ by
        rw [show (fun y ↦ coeff α (fiberJacobian φ y a r * fiberJacobian φ y b s * C (π₀ r s))) =
            fun y ↦ coeff α (fiberJacobian φ y a r * fiberJacobian φ y b s) * π₀ r s by
          ext y; rw [mul_comm _ (C _), coeff_C_mul]; ring]
        exact ContDiff.mul (by
          rw [show (fun y ↦ coeff α (fiberJacobian φ y a r * fiberJacobian φ y b s)) =
              fun y ↦ ∑ p ∈ Finset.antidiagonal α,
                coeff p.1 (fiberJacobian φ y a r) * coeff p.2 (fiberJacobian φ y b s) by
            ext y; simp only [coeff_mul]]
          exact ContDiff.sum fun p _ ↦ (hdiffJ a r p.1).mul (hdiffJ b s p.2)) contDiff_const
      rw [show (fun y ↦ ∑ r : ι, ∑ s : ι, fiberJacobian φ y a r * fiberJacobian φ y b s *
          C (π₀ r s)) = fun y ↦ ∑ r ∈ (Finset.univ : Finset ι),
            (fun r' y' ↦ ∑ s : ι, fiberJacobian φ y' a r' * fiberJacobian φ y' b s * C (π₀ r' s))
              r y from rfl,
        grothendieckConn_sum φ Finset.univ _ (fun r _ α ↦ by
          rw [show (fun y ↦ coeff α (∑ s : ι, fiberJacobian φ y a r * fiberJacobian φ y b s *
              C (π₀ r s))) = fun y ↦ ∑ s : ι, coeff α (fiberJacobian φ y a r *
              fiberJacobian φ y b s * C (π₀ r s)) by ext y; simp]
          exact ContDiff.sum fun s _ ↦ h_inner_cd r s α)] at hconn_eq
      have hterm : ∀ r : ι, grothendieckConn φ (fun y ↦ ∑ s : ι,
            fiberJacobian φ y a r * fiberJacobian φ y b s * C (π₀ r s)) x l =
          ∑ s : ι, ((fiberJacobian φ x a r *
            grothendieckConn φ (fun y ↦ fiberJacobian φ y b s) x l +
            grothendieckConn φ (fun y ↦ fiberJacobian φ y a r) x l * fiberJacobian φ x b s) *
            C (π₀ r s)) := fun r ↦ by
        rw [show (fun y ↦ ∑ s : ι, fiberJacobian φ y a r * fiberJacobian φ y b s * C (π₀ r s)) =
            fun y ↦ ∑ s ∈ (Finset.univ : Finset ι),
              (fun s' y' ↦ fiberJacobian φ y' a r * fiberJacobian φ y' b s' * C (π₀ r s')) s y
            from rfl,
          grothendieckConn_sum φ Finset.univ _ (fun s _ ↦ h_inner_cd r s)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hmul_cd : ∀ α, DifferentiableAt ℝ
            (fun y ↦ coeff α (fiberJacobian φ y a r * fiberJacobian φ y b s)) x := fun α ↦ by
          rw [show (fun y ↦ coeff α (fiberJacobian φ y a r * fiberJacobian φ y b s)) =
              fun y ↦ ∑ p ∈ Finset.antidiagonal α,
                coeff p.1 (fiberJacobian φ y a r) * coeff p.2 (fiberJacobian φ y b s) by
            ext y; simp only [coeff_mul]]
          exact (ContDiff.sum fun p _ ↦
            (hdiffJ a r p.1).mul (hdiffJ b s p.2)).differentiable (by simp) x
        have hc1 := grothendieckConn_mul φ
          (σ := fun y ↦ fiberJacobian φ y a r * fiberJacobian φ y b s)
          (τ := fun _ ↦ C (π₀ r s)) (x := x) (l := l) hmul_cd (fun α ↦ by simp)
        rw [grothendieckConn_C, mul_zero, zero_add] at hc1
        have hc2 := grothendieckConn_mul φ (σ := fun y ↦ fiberJacobian φ y a r)
          (τ := fun y ↦ fiberJacobian φ y b s) (x := x) (l := l)
          (fun α ↦ (hdiffJ a r α).differentiable (by simp) x)
          (fun α ↦ (hdiffJ b s α).differentiable (by simp) x)
        exact hc1.trans (congrArg (· * C (π₀ r s)) hc2)
      simp_rw [hterm, hconnJ] at hconn_eq
      rw [← hconn_eq, sub_eq_add_neg, add_comm]
      simp only [add_mul, neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_mul, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg Neg.neg ?_) (congrArg Neg.neg ?_) <;>
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun m _ ↦ by ring
  have hcontract : (∑ a : ι, ∑ b : ι, fiberJacobianInv φ x u a * fiberJacobianInv φ x v b *
      (-(∑ r : ι, ∑ s : ι, ∑ m : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) *
          fiberJacobian φ x a m * fiberJacobian φ x b s * C (π₀ r s)) -
      (∑ r : ι, ∑ s : ι, ∑ m : ι, fiberJacobian φ x a r *
          pderiv (R := ℝ) s (grothendieckR φ x l m) * fiberJacobian φ x b m * C (π₀ r s)))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by rw [hab a b, mul_zero]
  have hinv_entry : ∀ i j : ι, (∑ a : ι, fiberJacobianInv φ x i a * fiberJacobian φ x a j) =
      if i = j then 1 else 0 := fun i j ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg
      (fun M : Matrix ι ι _ ↦ M i j) (fiberJacobianInv_mul φ x)
  have hT1 : (∑ a : ι, ∑ b : ι, fiberJacobianInv φ x u a * fiberJacobianInv φ x v b *
      ∑ r : ι, ∑ s : ι, ∑ m : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) *
        fiberJacobian φ x a m * fiberJacobian φ x b s * C (π₀ r s)) =
      ∑ r : ι, pderiv (R := ℝ) r (grothendieckR φ x l u) * C (π₀ r v) := by
    calc (∑ a : ι, ∑ b : ι, fiberJacobianInv φ x u a * fiberJacobianInv φ x v b *
          ∑ r : ι, ∑ s : ι, ∑ m : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) *
            fiberJacobian φ x a m * fiberJacobian φ x b s * C (π₀ r s))
        = ∑ a : ι, ∑ b : ι, ∑ r : ι, ∑ s : ι, ∑ m : ι,
            fiberJacobianInv φ x u a * fiberJacobianInv φ x v b *
              (pderiv (R := ℝ) r (grothendieckR φ x l m) *
                fiberJacobian φ x a m * fiberJacobian φ x b s * C (π₀ r s)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
      _ = ∑ r : ι, ∑ s : ι, ∑ m : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) * C (π₀ r s) *
            (∑ a : ι, fiberJacobianInv φ x u a * fiberJacobian φ x a m) *
            (∑ b : ι, fiberJacobianInv φ x v b * fiberJacobian φ x b s) := by
          have hw1 : ∀ a : ι, (∑ b : ι, ∑ r : ι, ∑ s : ι, ∑ m : ι, fiberJacobianInv φ x u a *
              fiberJacobianInv φ x v b * (pderiv (R := ℝ) r (grothendieckR φ x l m) *
                fiberJacobian φ x a m * fiberJacobian φ x b s * C (π₀ r s))) =
              ∑ r : ι, ∑ s : ι, ∑ m : ι, ∑ b : ι, fiberJacobianInv φ x u a *
                fiberJacobianInv φ x v b * (pderiv (R := ℝ) r (grothendieckR φ x l m) *
                  fiberJacobian φ x a m * fiberJacobian φ x b s * C (π₀ r s)) := by
            intro a; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
          rw [Finset.sum_congr rfl fun a _ ↦ hw1 a, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          symm
          calc (pderiv (R := ℝ) r (grothendieckR φ x l m) * C (π₀ r s) *
                (∑ a : ι, fiberJacobianInv φ x u a * fiberJacobian φ x a m) *
                (∑ b : ι, fiberJacobianInv φ x v b * fiberJacobian φ x b s))
              = (∑ a : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) * C (π₀ r s) *
                  (fiberJacobianInv φ x u a * fiberJacobian φ x a m)) *
                  (∑ b : ι, fiberJacobianInv φ x v b * fiberJacobian φ x b s) := by
                congr 1; exact Finset.mul_sum _ _ _
            _ = ∑ a : ι, ∑ b : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) * C (π₀ r s) *
                  (fiberJacobianInv φ x u a * fiberJacobian φ x a m) *
                  (fiberJacobianInv φ x v b * fiberJacobian φ x b s) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
            _ = _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ r : ι, ∑ s : ι, ∑ m : ι, pderiv (R := ℝ) r (grothendieckR φ x l m) * C (π₀ r s) *
          (if u = m then 1 else 0) * (if v = s then 1 else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun m _ ↦ by rw [hinv_entry u m, hinv_entry v s]
      _ = ∑ r : ι, pderiv (R := ℝ) r (grothendieckR φ x l u) * C (π₀ r v) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single v (fun s _ hsv ↦ by simp [hsv.symm]) (fun hv ↦ by simp at hv),
            Finset.sum_eq_single u (fun m _ hmu ↦ by simp [hmu.symm]) (fun hu ↦ by simp at hu)]
          simp
  have hT2 : (∑ a : ι, ∑ b : ι, fiberJacobianInv φ x u a * fiberJacobianInv φ x v b *
      ∑ r : ι, ∑ s : ι, ∑ m : ι, fiberJacobian φ x a r *
        pderiv (R := ℝ) s (grothendieckR φ x l m) * fiberJacobian φ x b m * C (π₀ r s)) =
      ∑ s : ι, pderiv (R := ℝ) s (grothendieckR φ x l v) * C (π₀ u s) := by
    calc (∑ a : ι, ∑ b : ι, fiberJacobianInv φ x u a * fiberJacobianInv φ x v b *
          ∑ r : ι, ∑ s : ι, ∑ m : ι, fiberJacobian φ x a r *
            pderiv (R := ℝ) s (grothendieckR φ x l m) * fiberJacobian φ x b m * C (π₀ r s))
        = ∑ a : ι, ∑ b : ι, ∑ r : ι, ∑ s : ι, ∑ m : ι,
            fiberJacobianInv φ x u a * fiberJacobianInv φ x v b *
              (fiberJacobian φ x a r * pderiv (R := ℝ) s (grothendieckR φ x l m) *
                fiberJacobian φ x b m * C (π₀ r s)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
      _ = ∑ r : ι, ∑ s : ι, ∑ m : ι, pderiv (R := ℝ) s (grothendieckR φ x l m) * C (π₀ r s) *
            (∑ a : ι, fiberJacobianInv φ x u a * fiberJacobian φ x a r) *
            (∑ b : ι, fiberJacobianInv φ x v b * fiberJacobian φ x b m) := by
          have hw1 : ∀ a : ι, (∑ b : ι, ∑ r : ι, ∑ s : ι, ∑ m : ι, fiberJacobianInv φ x u a *
              fiberJacobianInv φ x v b * (fiberJacobian φ x a r *
                pderiv (R := ℝ) s (grothendieckR φ x l m) * fiberJacobian φ x b m * C (π₀ r s))) =
              ∑ r : ι, ∑ s : ι, ∑ m : ι, ∑ b : ι, fiberJacobianInv φ x u a *
                fiberJacobianInv φ x v b * (fiberJacobian φ x a r *
                  pderiv (R := ℝ) s (grothendieckR φ x l m) * fiberJacobian φ x b m *
                  C (π₀ r s)) := by
            intro a; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
          rw [Finset.sum_congr rfl fun a _ ↦ hw1 a, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          symm
          calc (pderiv (R := ℝ) s (grothendieckR φ x l m) * C (π₀ r s) *
                (∑ a : ι, fiberJacobianInv φ x u a * fiberJacobian φ x a r) *
                (∑ b : ι, fiberJacobianInv φ x v b * fiberJacobian φ x b m))
              = (∑ a : ι, pderiv (R := ℝ) s (grothendieckR φ x l m) * C (π₀ r s) *
                  (fiberJacobianInv φ x u a * fiberJacobian φ x a r)) *
                  (∑ b : ι, fiberJacobianInv φ x v b * fiberJacobian φ x b m) := by
                congr 1; exact Finset.mul_sum _ _ _
            _ = ∑ a : ι, ∑ b : ι, pderiv (R := ℝ) s (grothendieckR φ x l m) * C (π₀ r s) *
                  (fiberJacobianInv φ x u a * fiberJacobian φ x a r) *
                  (fiberJacobianInv φ x v b * fiberJacobian φ x b m) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
            _ = _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ r : ι, ∑ s : ι, ∑ m : ι, pderiv (R := ℝ) s (grothendieckR φ x l m) * C (π₀ r s) *
          (if u = r then 1 else 0) * (if v = m then 1 else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun m _ ↦ by rw [hinv_entry u r, hinv_entry v m]
      _ = ∑ s : ι, pderiv (R := ℝ) s (grothendieckR φ x l v) * C (π₀ u s) := by
          rw [Finset.sum_eq_single u (fun r _ hru ↦ Finset.sum_eq_zero fun s _ ↦
            Finset.sum_eq_zero fun m _ ↦ by simp [hru.symm]) (fun hu ↦ by simp at hu)]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single v (fun m _ hmv ↦ by simp [hmv.symm]) (fun hv ↦ by simp at hv)]
          simp
  simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hcontract
  rw [hT1, hT2] at hcontract
  have hsum_zero : (∑ r : ι, pderiv (R := ℝ) r (grothendieckR φ x l u) * C (π₀ r v)) +
      (∑ s : ι, pderiv (R := ℝ) s (grothendieckR φ x l v) * C (π₀ u s)) = 0 := by
    linear_combination -hcontract
  have hrewrite : (∑ r : ι, pderiv (R := ℝ) r (grothendieckR φ x l u) * C (π₀ r v)) =
      -∑ r : ι, C (π₀ v r) * pderiv (R := ℝ) r (grothendieckR φ x l u) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hπ_skew r v, map_neg]; ring
  rw [hrewrite] at hsum_zero
  calc (∑ m : ι, C (π₀ u m) * pderiv (R := ℝ) m (grothendieckR φ x l v))
      = ∑ s : ι, pderiv (R := ℝ) s (grothendieckR φ x l v) * C (π₀ u s) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ m : ι, C (π₀ v m) * pderiv (R := ℝ) m (grothendieckR φ x l u) :=
        eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hsum_zero)

/-- Local fiber Hamiltonian `H_l` generating the deformed connection via `(2/ħ)[H_l, ·]_⋆`. -/
@[expose] def symplecticHamiltonian (φ : FormalExpMap ι) (ω₀ : ι → ι → ℝ) (x : ι → ℝ) (l : ι) :
    MvPowerSeries ι ℝ := fun α ↦
  if α = 0 then 0
  else (α.degree : ℝ)⁻¹ * ∑ a ∈ α.support,
    coeff (α - Finsupp.single a 1) (∑ m : ι, C (-ω₀ a m) * grothendieckR φ x l m)

theorem coeff_symplecticHamiltonian (φ : FormalExpMap ι) (ω₀ : ι → ι → ℝ) (x : ι → ℝ)
    (l : ι) (α : ι →₀ ℕ) :
    coeff α (symplecticHamiltonian φ ω₀ x l) =
      if α = 0 then 0 else (α.degree : ℝ)⁻¹ * ∑ a ∈ α.support,
        coeff (α - Finsupp.single a 1) (∑ m : ι, C (-ω₀ a m) * grothendieckR φ x l m) := rfl

@[simp] theorem constantCoeff_symplecticHamiltonian (φ : FormalExpMap ι) (ω₀ : ι → ι → ℝ)
    (x : ι → ℝ) (l : ι) : constantCoeff (symplecticHamiltonian φ ω₀ x l) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_symplecticHamiltonian]; simp

theorem smooth_coeff_symplecticHamiltonian (φ : FormalExpMap ι) (ω₀ : ι → ι → ℝ) (l : ι)
    (α : ι →₀ ℕ) : ContDiff ℝ ⊤ (fun x ↦ coeff α (symplecticHamiltonian φ ω₀ x l)) := by
  by_cases hα : α = 0
  · subst hα
    rw [show (fun x ↦ coeff (0 : ι →₀ ℕ) (symplecticHamiltonian φ ω₀ x l)) = fun _ ↦ 0 from
      funext fun x ↦ by
        simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_symplecticHamiltonian]]
    exact contDiff_const
  · rw [show (fun x ↦ coeff α (symplecticHamiltonian φ ω₀ x l)) = fun x ↦ (α.degree : ℝ)⁻¹ *
        ∑ a ∈ α.support, ∑ m : ι, (-ω₀ a m) *
          coeff (α - Finsupp.single a 1) (grothendieckR φ x l m) by
      ext x; rw [coeff_symplecticHamiltonian]; simp [hα]]
    exact ContDiff.mul contDiff_const (ContDiff.sum fun a _ ↦ ContDiff.sum fun m _ ↦
      ContDiff.mul contDiff_const (smooth_coeff_grothendieckR φ l m _))

theorem pderiv_symplecticHamiltonian (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (x : ι → ℝ) (l a : ι) :
    pderiv (R := ℝ) a (symplecticHamiltonian φ ω₀ x l) =
      ∑ m : ι, C (-ω₀ a m) * grothendieckR φ x l m := by
  have hfp : symplecticHamiltonian φ ω₀ x l =
      closedFiberPoincare (fun b ↦ ∑ m : ι, C (-ω₀ b m) * grothendieckR φ x l m) := rfl
  rw [hfp]
  refine pderiv_closedFiberPoincare (fun u v ↦ ?_) a
  have hωπ : ∀ i j : ι, ∑ k : ι, (-ω₀ i k) * π₀ k j = if i = j then -1 else 0 := fun i j ↦ by
    have hs : ∑ k : ι, π₀ j k * ω₀ k i = if j = i then 1 else 0 := hinv j i
    calc (∑ k : ι, (-ω₀ i k) * π₀ k j)
        = -∑ k : ι, π₀ j k * ω₀ k i := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hω_skew k i, hπ_skew j k]; ring
      _ = if i = j then -1 else 0 := by
          rw [hs]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hcomm := symplectic_comm_grothendieckR φ hπ_skew hpres x l
  have hL : (∑ r : ι, ∑ s : ι, C (-ω₀ u r) * C (-ω₀ v s) *
      ∑ m : ι, C (π₀ r m) * pderiv (R := ℝ) m (grothendieckR φ x l s)) =
      -∑ s : ι, C (-ω₀ v s) * pderiv (R := ℝ) u (grothendieckR φ x l s) := by
    calc (∑ r : ι, ∑ s : ι, C (-ω₀ u r) * C (-ω₀ v s) *
          ∑ m : ι, C (π₀ r m) * pderiv (R := ℝ) m (grothendieckR φ x l s))
        = ∑ s : ι, ∑ m : ι, ∑ r : ι,
            C (-ω₀ u r) * C (-ω₀ v s) * (C (π₀ r m) * pderiv (R := ℝ) m (grothendieckR φ x l s)) :=
          by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
      _ = ∑ s : ι, C (-ω₀ v s) * ∑ m : ι,
            C (∑ r : ι, (-ω₀ u r) * π₀ r m) * pderiv (R := ℝ) m (grothendieckR φ x l s) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul]; ring
      _ = ∑ s : ι, C (-ω₀ v s) * (-pderiv (R := ℝ) u (grothendieckR φ x l s)) := by
          refine Finset.sum_congr rfl fun s _ ↦ congrArg (C (-ω₀ v s) * ·) ?_
          simp_rw [hωπ]
          rw [Finset.sum_eq_single u (fun m _ hmu ↦ by simp [hmu.symm]) (fun hu ↦ by simp at hu)]
          simp
      _ = -∑ s : ι, C (-ω₀ v s) * pderiv (R := ℝ) u (grothendieckR φ x l s) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_neg _ _
  have hR : (∑ r : ι, ∑ s : ι, C (-ω₀ u r) * C (-ω₀ v s) *
      ∑ m : ι, C (π₀ s m) * pderiv (R := ℝ) m (grothendieckR φ x l r)) =
      -∑ r : ι, C (-ω₀ u r) * pderiv (R := ℝ) v (grothendieckR φ x l r) := by
    calc (∑ r : ι, ∑ s : ι, C (-ω₀ u r) * C (-ω₀ v s) *
          ∑ m : ι, C (π₀ s m) * pderiv (R := ℝ) m (grothendieckR φ x l r))
        = ∑ r : ι, ∑ m : ι, ∑ s : ι,
            C (-ω₀ u r) * C (-ω₀ v s) * (C (π₀ s m) * pderiv (R := ℝ) m (grothendieckR φ x l r)) :=
          by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
      _ = ∑ r : ι, C (-ω₀ u r) * ∑ m : ι,
            C (∑ s : ι, (-ω₀ v s) * π₀ s m) * pderiv (R := ℝ) m (grothendieckR φ x l r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [map_mul]; ring
      _ = ∑ r : ι, C (-ω₀ u r) * (-pderiv (R := ℝ) v (grothendieckR φ x l r)) := by
          refine Finset.sum_congr rfl fun r _ ↦ congrArg (C (-ω₀ u r) * ·) ?_
          simp_rw [hωπ]
          rw [Finset.sum_eq_single v (fun m _ hmv ↦ by simp [hmv.symm]) (fun hv ↦ by simp at hv)]
          simp
      _ = -∑ r : ι, C (-ω₀ u r) * pderiv (R := ℝ) v (grothendieckR φ x l r) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_neg _ _
  have heq : (∑ r : ι, ∑ s : ι, C (-ω₀ u r) * C (-ω₀ v s) *
      ∑ m : ι, C (π₀ r m) * pderiv (R := ℝ) m (grothendieckR φ x l s)) =
      ∑ r : ι, ∑ s : ι, C (-ω₀ u r) * C (-ω₀ v s) *
      ∑ m : ι, C (π₀ s m) * pderiv (R := ℝ) m (grothendieckR φ x l r) :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [hcomm r s]
  rw [hL, hR] at heq
  simp only [map_sum, Derivation.leibniz, pderiv_C, mul_zero, add_zero, smul_eq_mul]
  exact neg_inj.mp heq

/-- Reconstructing `grothendieckR φ x l k` from `symplecticHamiltonian`. -/
theorem sum_pi_pderiv_symplecticHamiltonian (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (x : ι → ℝ) (l k : ι) :
    ∑ i : ι, C (π₀ i k) * pderiv (R := ℝ) i (symplecticHamiltonian φ ω₀ x l) =
      grothendieckR φ x l k := by
  simp_rw [pderiv_symplecticHamiltonian φ hπ_skew hω_skew hinv hpres, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m : ι, (∑ i : ι, C (π₀ i k) * (C (-ω₀ i m) * grothendieckR φ x l m)) =
      if k = m then grothendieckR φ x l m else 0 := fun m ↦ by
    have hc : (∑ i : ι, π₀ k i * ω₀ i m) = if k = m then 1 else 0 := hinv k m
    have hcoeff : (∑ i : ι, C (π₀ i k) * C (-ω₀ i m)) =
        if k = m then (1 : MvPowerSeries ι ℝ) else 0 := by
      simp_rw [← map_mul, ← map_sum]
      rw [show (∑ i : ι, π₀ i k * (-ω₀ i m)) = ∑ i : ι, π₀ k i * ω₀ i m from
        Finset.sum_congr rfl fun i _ ↦ by rw [hπ_skew k i, hω_skew m i]; ring, hc]
      split_ifs <;> simp
    calc (∑ i : ι, C (π₀ i k) * (C (-ω₀ i m) * grothendieckR φ x l m))
        = (∑ i : ι, C (π₀ i k) * C (-ω₀ i m)) * grothendieckR φ x l m := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = if k = m then grothendieckR φ x l m else 0 := by rw [hcoeff]; split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (fun hk ↦ by simp at hk)]
  simp

omit [Fintype ι] [DecidableEq ι] in
private lemma iterPDerivFin_sum {κ : Type*} (S : Finset κ) (f : κ → MvPowerSeries ι ℝ)
    (n : ℕ) (I : Fin n → ι) :
    iterPDerivFin n I (∑ k ∈ S, f k) = ∑ k ∈ S, iterPDerivFin n I (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterPDerivFin_add, ih]

omit [DecidableEq ι] in
private lemma starBracket_coeff_const (m : ℕ) {π₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (u v : MvPowerSeries ι ℝ) :
    symplecticStarTerm m (fun i j ↦ C (π₀ i j)) u v -
      symplecticStarTerm m (fun i j ↦ C (π₀ i j)) v u =
    ((1 - (-1 : ℝ) ^ m) / ((2 : ℝ) ^ (2 * m) * (m.factorial : ℝ))) •
      bivectorContract m (fun i j ↦ C (π₀ i j)) u v := by
  have hskew := bivectorContract_skew m (P := fun i j ↦ C (π₀ i j))
    (fun i j ↦ by rw [hπ_skew i j, map_neg]) u v
  rw [symplecticStarTerm_def, symplecticStarTerm_def, hskew, smul_smul, ← sub_smul]
  congr 1; ring

/-- All-orders Moyal–Hamiltonian identity: `A_n(R_l, π₀)(σ) = [2 H_l, σ]_{⋆, n+1}`. -/
theorem deformedConnTerm_eq_starBracketCoeff (n : ℕ) (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (x : ι → ℝ) (l : ι) (σ : MvPowerSeries ι ℝ) :
    deformedConnTerm n (grothendieckR φ x) (fun i j ↦ C (π₀ i j)) σ l =
      symplecticStarTerm (n + 1) (fun i j ↦ C (π₀ i j))
        (2 • symplecticHamiltonian φ ω₀ x l) σ -
      symplecticStarTerm (n + 1) (fun i j ↦ C (π₀ i j))
        σ (2 • symplecticHamiltonian φ ω₀ x l) := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let H := symplecticHamiltonian φ ω₀ x l
  have h2H : (2 : ℕ) • H = (2 : ℝ) • H := by ext α; simp [two_smul]
  rw [starBracket_coeff_const (n + 1) hπ_skew (2 • H) σ, h2H, bivectorContract_smul_left,
    smul_smul, bivectorContract_succ]
  have hcontr : (∑ i : ι, ∑ j : ι, P₀ i j *
      bivectorContract n P₀ (pderiv (R := ℝ) i H) (pderiv (R := ℝ) j σ)) =
      ∑ k : ι, ∑ I : Fin n → ι, ∑ J : Fin n → ι, (∏ r : Fin n, P₀ (I r) (J r)) *
        iterPDerivFin n I (grothendieckR φ x l k) * pderiv (R := ℝ) k (iterPDerivFin n J σ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [bivectorContract_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hsw : (∑ i : ι, ∑ J : Fin n → ι, P₀ i k *
        ((∏ r : Fin n, P₀ (I r) (J r)) * iterPDerivFin n I (pderiv (R := ℝ) i H) *
          iterPDerivFin n J (pderiv (R := ℝ) k σ))) =
        ∑ J : Fin n → ι, ∑ i : ι, P₀ i k *
          ((∏ r : Fin n, P₀ (I r) (J r)) * iterPDerivFin n I (pderiv (R := ℝ) i H) *
            iterPDerivFin n J (pderiv (R := ℝ) k σ)) := Finset.sum_comm
    rw [hsw]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    calc (∑ i : ι, P₀ i k * ((∏ r : Fin n, P₀ (I r) (J r)) *
          iterPDerivFin n I (pderiv (R := ℝ) i H) * iterPDerivFin n J (pderiv (R := ℝ) k σ)))
        = (∏ r : Fin n, P₀ (I r) (J r)) *
            (∑ i : ι, iterPDerivFin n I (C (π₀ i k) * pderiv (R := ℝ) i H)) *
            pderiv (R := ℝ) k (iterPDerivFin n J σ) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iterPDerivFin_C_mul, pderiv_iterPDerivFin]; dsimp only [P₀]; ring
      _ = _ := by
          rw [← iterPDerivFin_sum Finset.univ,
            sum_pi_pderiv_symplecticHamiltonian φ hπ_skew hω_skew hinv hpres]
  rw [hcontr, deformedConnTerm_eq_formula]; congr 1
  rw [show 1 - (-1 : ℝ) ^ (n + 1) = 1 + (-1 : ℝ) ^ n by rw [pow_succ]; ring,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
  have hne : (2 : ℝ) ^ (2 * n + 1) * ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hne]; ring

omit [Fintype ι] in
private lemma baseDeriv_sum {κ : Type*} [Finite ι] (l : ι) (x : ι → ℝ) (S : Finset κ)
    (F : κ → (ι → ℝ) → MvPowerSeries ι ℝ)
    (hF : ∀ k ∈ S, ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (F k y)) x) :
    baseDeriv l (fun y ↦ ∑ k ∈ S, F k y) x = ∑ k ∈ S, baseDeriv l (F k) x := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hadd : ∀ {A B : (ι → ℝ) → MvPowerSeries ι ℝ},
      (∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (A y)) x) →
      (∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (B y)) x) →
      baseDeriv l (fun y ↦ A y + B y) x = baseDeriv l A x + baseDeriv l B x := by
    intro A B hA hB; ext α; simp only [coeff_baseDeriv, map_add]
    have hs : (fun y ↦ coeff α (A y) + coeff α (B y)) =
        (fun y ↦ coeff α (A y)) + (fun y ↦ coeff α (B y)) := rfl
    rw [hs, fderiv_add (hA α) (hB α), add_apply]
  induction S using Finset.induction_on with
  | empty => ext α; simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hsum_diff : ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (∑ j ∈ s, F j y)) x := fun α ↦ by
      simp_rw [map_sum]
      exact DifferentiableAt.fun_sum fun j hj ↦ hF j (Finset.mem_insert_of_mem hj) α
    exact (hadd (hF k (Finset.mem_insert_self k s)) hsum_diff).trans
      (congrArg _ (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))

/-- Base partial derivative satisfies the Leibniz rule for the constant-bivector star product. -/
theorem baseDerivPS_symplecticStar_const (l : ι) (π₀ : ι → ι → ℝ)
    {σ τ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} {x : ι → ℝ}
    (hσ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))) x)
    (hτ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (τ y))) x) :
    baseDerivPS l (fun y ↦ symplecticStar (fun i j ↦ C (π₀ i j)) (σ y) (τ y)) x =
      symplecticStar (fun i j ↦ C (π₀ i j)) (baseDerivPS l σ x) (τ x) +
        symplecticStar (fun i j ↦ C (π₀ i j)) (σ x) (baseDerivPS l τ x) := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  have hbd_mul : ∀ {F G : (ι → ℝ) → MvPowerSeries ι ℝ},
      (∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (F y)) x) →
      (∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (G y)) x) →
      baseDeriv l (fun y ↦ F y * G y) x = F x * baseDeriv l G x + baseDeriv l F x * G x := by
    intro F G hF hG; ext α; simp only [coeff_baseDeriv, map_add, coeff_mul]
    have hf : (fun y ↦ ∑ p ∈ Finset.antidiagonal α, coeff p.1 (F y) * coeff p.2 (G y)) =
        ∑ p ∈ Finset.antidiagonal α, fun y ↦ coeff p.1 (F y) * coeff p.2 (G y) := by ext y; simp
    rw [hf, fderiv_sum fun p _ ↦ (hF p.1).mul (hG p.2), sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hm : (fun y ↦ coeff p.1 (F y) * coeff p.2 (G y)) =
        (fun y ↦ coeff p.1 (F y)) * (fun y ↦ coeff p.2 (G y)) := rfl
    rw [hm, fderiv_mul (hF p.1) (hG p.2)]; simp [smul_eq_mul, mul_comm]
  have hdiff_iter : ∀ (F : (ι → ℝ) → MvPowerSeries ι ℝ) (k : ℕ) (I : Fin k → ι),
      (∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (F y)) x) →
      ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (iterPDerivFin k I (F y))) x := by
    intro F k I hF; induction k with
    | zero => intro α; simp only [iterPDerivFin_zero]; exact hF α
    | succ m ih =>
      intro α; simp_rw [iterPDerivFin_succ, coeff_pderiv]
      exact (ih (Fin.tail I) (α + Finsupp.single (I 0) 1)).mul_const _
  have hbase_iter : ∀ (F : (ι → ℝ) → MvPowerSeries ι ℝ) (k : ℕ) (I : Fin k → ι),
      (∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (F y)) x) →
      baseDeriv l (fun y ↦ iterPDerivFin k I (F y)) x =
        iterPDerivFin k I (baseDeriv l F x) := by
    intro F k I hF; induction k with
    | zero => simp only [iterPDerivFin_zero]
    | succ m ih =>
      simp_rw [iterPDerivFin_succ]; rw [← ih (Fin.tail I)]
      ext α; simp only [coeff_baseDeriv, coeff_pderiv]
      rw [fderiv_mul_const (hdiff_iter F m (Fin.tail I) hF _), smul_apply, smul_eq_mul, mul_comm]
  have hdiff_bc : ∀ (a b c : ℕ) (α : ι →₀ ℕ), DifferentiableAt ℝ (fun y ↦ coeff α
      (bivectorContract a P₀ (PowerSeries.coeff b (σ y)) (PowerSeries.coeff c (τ y)))) x :=
    fun a b c α ↦ by
      simp only [bivectorContract_def, map_sum, coeff_mul]
      refine DifferentiableAt.fun_sum fun I _ ↦ DifferentiableAt.fun_sum fun J _ ↦
        DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.mul
          (DifferentiableAt.fun_sum fun q _ ↦ (differentiableAt_const _).mul
            (hdiff_iter _ a I (hσ b) q.2))
          (hdiff_iter _ a J (hτ c) p.2)
  have hbase_prod : ∀ (a b c : ℕ),
      baseDeriv l (fun y ↦ symplecticStarTerm a P₀
        (PowerSeries.coeff b (σ y)) (PowerSeries.coeff c (τ y))) x =
      symplecticStarTerm a P₀ (baseDeriv l (fun y ↦ PowerSeries.coeff b (σ y)) x)
        (PowerSeries.coeff c (τ x)) +
      symplecticStarTerm a P₀ (PowerSeries.coeff b (σ x))
        (baseDeriv l (fun y ↦ PowerSeries.coeff c (τ y)) x) := fun a b c ↦ by
    let fac : ℝ := ((2 : ℝ) ^ (2 * a) * (a.factorial : ℝ))⁻¹
    have hsm : ∀ (G : (ι → ℝ) → MvPowerSeries ι ℝ),
        (∀ α, DifferentiableAt ℝ (fun y ↦ coeff α (G y)) x) →
        baseDeriv l (fun y ↦ fac • G y) x = fac • baseDeriv l G x := fun G hG ↦ by
      ext α; simp only [coeff_baseDeriv, coeff_smul]
      rw [fderiv_const_mul (hG α), smul_apply, smul_eq_mul]
    simp only [symplecticStarTerm_def]
    rw [hsm _ (hdiff_bc a b c), ← smul_add]; congr 1
    simp only [bivectorContract_def]
    have hdiff_term : ∀ I J : Fin a → ι, ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α
        ((∏ k : Fin a, P₀ (I k) (J k)) * iterPDerivFin a I (PowerSeries.coeff b (σ y)) *
          iterPDerivFin a J (PowerSeries.coeff c (τ y)))) x := fun I J α ↦ by
      simp only [coeff_mul]
      refine DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.mul
        (DifferentiableAt.fun_sum fun q _ ↦ (differentiableAt_const _).mul
          (hdiff_iter _ a I (hσ b) q.2))
        (hdiff_iter _ a J (hτ c) p.2)
    have hsum1 := baseDeriv_sum l x (Finset.univ : Finset (Fin a → ι)) (fun I y ↦
        ∑ J : Fin a → ι, (∏ k : Fin a, P₀ (I k) (J k)) *
          iterPDerivFin a I (PowerSeries.coeff b (σ y)) *
          iterPDerivFin a J (PowerSeries.coeff c (τ y)))
      (fun I _ α ↦ by
        rw [show (fun y ↦ coeff α (∑ J : Fin a → ι, (∏ k : Fin a, P₀ (I k) (J k)) *
            iterPDerivFin a I (PowerSeries.coeff b (σ y)) *
            iterPDerivFin a J (PowerSeries.coeff c (τ y)))) =
            fun y ↦ ∑ J : Fin a → ι, coeff α ((∏ k : Fin a, P₀ (I k) (J k)) *
              iterPDerivFin a I (PowerSeries.coeff b (σ y)) *
              iterPDerivFin a J (PowerSeries.coeff c (τ y))) by ext y; simp]
        exact DifferentiableAt.fun_sum fun J _ ↦ hdiff_term I J α)
    rw [hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hsum2 := baseDeriv_sum l x (Finset.univ : Finset (Fin a → ι)) (fun J y ↦
        (∏ k : Fin a, P₀ (I k) (J k)) * iterPDerivFin a I (PowerSeries.coeff b (σ y)) *
          iterPDerivFin a J (PowerSeries.coeff c (τ y)))
      (fun J _ ↦ hdiff_term I J)
    rw [hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hdm : ∀ α, DifferentiableAt ℝ (fun y ↦ coeff α ((∏ k : Fin a, P₀ (I k) (J k)) *
        iterPDerivFin a I (PowerSeries.coeff b (σ y)))) x := fun α ↦ by
      simp only [coeff_mul]
      exact DifferentiableAt.fun_sum fun q _ ↦ (differentiableAt_const _).mul
        (hdiff_iter _ a I (hσ b) q.2)
    have hmul1 := hbd_mul hdm (hdiff_iter _ a J (hτ c))
    have hmul2 := hbd_mul (F := fun _ ↦ ∏ k : Fin a, P₀ (I k) (J k))
      (fun _ ↦ differentiableAt_const _) (hdiff_iter _ a I (hσ b))
    have hC0 : baseDeriv l (fun _ : ι → ℝ ↦ ∏ k : Fin a, P₀ (I k) (J k)) x = 0 := by ext α; simp
    rw [hmul1, hmul2, hC0, zero_mul, add_zero, hbase_iter _ a I (hσ b), hbase_iter _ a J (hτ c)]
    ring
  apply PowerSeries.ext; intro n; simp only [coeff_baseDerivPS, map_add, coeff_symplecticStar]
  have hdiff_starTerm : ∀ (a b c : ℕ) (α : ι →₀ ℕ), DifferentiableAt ℝ (fun y ↦ coeff α
      (symplecticStarTerm a P₀ (PowerSeries.coeff b (σ y)) (PowerSeries.coeff c (τ y)))) x :=
    fun a b c α ↦ by
      simp only [symplecticStarTerm_def, coeff_smul]
      exact (hdiff_bc a b c α).const_mul _
  have hsumP := baseDeriv_sum l x (Finset.antidiagonal n) (fun p y ↦
      ∑ q ∈ Finset.antidiagonal p.2,
        symplecticStarTerm p.1 P₀ (PowerSeries.coeff q.1 (σ y)) (PowerSeries.coeff q.2 (τ y)))
    (fun p _ α ↦ by
      rw [show (fun y ↦ coeff α (∑ q ∈ Finset.antidiagonal p.2,
          symplecticStarTerm p.1 P₀ (PowerSeries.coeff q.1 (σ y))
            (PowerSeries.coeff q.2 (τ y)))) =
          fun y ↦ ∑ q ∈ Finset.antidiagonal p.2, coeff α
            (symplecticStarTerm p.1 P₀ (PowerSeries.coeff q.1 (σ y))
              (PowerSeries.coeff q.2 (τ y))) by ext y; simp]
      exact DifferentiableAt.fun_sum fun q _ ↦ hdiff_starTerm p.1 q.1 q.2 α)
  rw [hsumP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsumQ := baseDeriv_sum l x (Finset.antidiagonal p.2) (fun q y ↦
      symplecticStarTerm p.1 P₀ (PowerSeries.coeff q.1 (σ y)) (PowerSeries.coeff q.2 (τ y)))
    (fun q _ ↦ hdiff_starTerm p.1 q.1 q.2)
  rw [hsumQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ hbase_prod p.1 q.1 q.2

/-- Moyal–Hamiltonian equation for `deformedConn` when `φ` preserves a constant symplectic
bivector `(π₀, ω₀)`. -/
theorem X_mul_deformedConn_eq_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (σ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)) (x : ι → ℝ) (l : ι) :
    PowerSeries.X * deformedConn φ (fun _ i j ↦ C (π₀ i j)) σ x l =
      PowerSeries.X * baseDerivPS l σ x +
        (symplecticStar (fun i j ↦ C (π₀ i j))
          (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x l)) (σ x) -
         symplecticStar (fun i j ↦ C (π₀ i j))
          (σ x) (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x l))) := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let H := 2 • symplecticHamiltonian φ ω₀ x l
  have hX_coeff : ∀ (f : PowerSeries (MvPowerSeries ι ℝ)) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.X * f) =
        if n = 0 then 0 else PowerSeries.coeff (n - 1) f := fun f n ↦ by
    cases n with
    | zero => simp [PowerSeries.coeff_mul, PowerSeries.coeff_X]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, m)]
      · simp
      · rintro ⟨a, b⟩ hab hne
        have ha : a ≠ 1 := fun ha1 ↦ hne (by
          subst ha1; simp only [Finset.mem_antidiagonal] at hab; exact Prod.ext rfl (by omega))
        simp [PowerSeries.coeff_X, ha]
      · simp [Finset.mem_antidiagonal, add_comm]
  have hC_star_L : ∀ (n : ℕ), PowerSeries.coeff n (symplecticStar P₀ (PowerSeries.C H) (σ x)) =
      ∑ p ∈ Finset.antidiagonal n, symplecticStarTerm p.1 P₀ H (PowerSeries.coeff p.2 (σ x)) :=
    fun n ↦ by
      rw [coeff_symplecticStar]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single (0, p.2)]
      · simp
      · rintro ⟨a, b⟩ hab hne
        have ha : a ≠ 0 := fun ha0 ↦ hne (by
          subst ha0; simp only [Finset.mem_antidiagonal] at hab; exact Prod.ext rfl (by omega))
        simp [PowerSeries.coeff_C_of_ne_zero ha, symplecticStarTerm_def, bivectorContract_def]
      · simp
  have hC_star_R : ∀ (n : ℕ), PowerSeries.coeff n (symplecticStar P₀ (σ x) (PowerSeries.C H)) =
      ∑ p ∈ Finset.antidiagonal n, symplecticStarTerm p.1 P₀ (PowerSeries.coeff p.2 (σ x)) H :=
    fun n ↦ by
      rw [coeff_symplecticStar]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single (p.2, 0)]
      · simp
      · rintro ⟨a, b⟩ hab hne
        have hb : b ≠ 0 := fun hb0 ↦ hne (by
          subst hb0; simp only [Finset.mem_antidiagonal] at hab; exact Prod.ext (by omega) rfl)
        simp [PowerSeries.coeff_C_of_ne_zero hb, symplecticStarTerm_def, bivectorContract_def]
      · simp
  apply PowerSeries.ext; intro n; cases n with
  | zero =>
    rw [hX_coeff, map_add, hX_coeff]
    simp only [↓reduceIte, map_sub, coeff_zero_symplecticStar, PowerSeries.coeff_zero_C]
    simp [mul_comm]
  | succ m =>
    rw [hX_coeff, map_add, hX_coeff]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      map_sub, coeff_deformedConn, coeff_baseDerivPS]
    congr 1
    change _ = PowerSeries.coeff (m + 1) (symplecticStar P₀ (PowerSeries.C H) (σ x)) -
      PowerSeries.coeff (m + 1) (symplecticStar P₀ (σ x) (PowerSeries.C H))
    rw [hC_star_L, hC_star_R,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ symplecticStarTerm a P₀ H (PowerSeries.coeff b (σ x))),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ symplecticStarTerm a P₀ (PowerSeries.coeff b (σ x)) H),
      Finset.sum_range_succ'
        (fun k ↦ symplecticStarTerm k P₀ H (PowerSeries.coeff (m + 1 - k) (σ x))),
      Finset.sum_range_succ'
        (fun k ↦ symplecticStarTerm k P₀ (PowerSeries.coeff (m + 1 - k) (σ x)) H)]
    simp only [Nat.sub_zero, symplecticStarTerm_zero, Nat.succ_sub_succ_eq_sub, mul_comm H]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ deformedConnTerm a (grothendieckR φ x) (fun i j ↦ C (π₀ i j))
          (PowerSeries.coeff b (σ x)) l)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact deformedConnTerm_eq_starBracketCoeff k φ hπ_skew hω_skew hinv hpres x l
      (PowerSeries.coeff (m - k) (σ x))

/-- All-orders Leibniz derivation rule for `deformedConn` on `symplecticStar` when `φ` preserves a
constant symplectic bivector `(π₀, ω₀)`. -/
theorem deformedConn_star_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    {σ τ : (ι → ℝ) → PowerSeries (MvPowerSeries ι ℝ)} (x : ι → ℝ) (l : ι)
    (hσ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (σ y))) x)
    (hτ : ∀ m α, DifferentiableAt ℝ (fun y ↦ coeff α (PowerSeries.coeff m (τ y))) x) :
    deformedConn φ (fun _ i j ↦ C (π₀ i j))
        (fun y ↦ symplecticStar (fun i j ↦ C (π₀ i j)) (σ y) (τ y)) x l =
      symplecticStar (fun i j ↦ C (π₀ i j)) (σ x)
        (deformedConn φ (fun _ i j ↦ C (π₀ i j)) τ x l) +
      symplecticStar (fun i j ↦ C (π₀ i j))
        (deformedConn φ (fun _ i j ↦ C (π₀ i j)) σ x l) (τ x) := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let H := PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x l)
  apply PowerSeries.X_mul_cancel
  have hLHS : PowerSeries.X * deformedConn φ (fun _ i j ↦ C (π₀ i j))
      (fun y ↦ symplecticStar (fun i j ↦ C (π₀ i j)) (σ y) (τ y)) x l =
      PowerSeries.X * symplecticStar P₀ (baseDerivPS l σ x) (τ x) +
        PowerSeries.X * symplecticStar P₀ (σ x) (baseDerivPS l τ x) +
        (symplecticStar P₀ H (symplecticStar P₀ (σ x) (τ x)) -
          symplecticStar P₀ (symplecticStar P₀ (σ x) (τ x)) H) := by
    rw [X_mul_deformedConn_eq_const φ hπ_skew hω_skew hinv hpres,
      baseDerivPS_symplecticStar_const l π₀ hσ hτ, mul_add]
  have hRHS : PowerSeries.X * (symplecticStar (fun i j ↦ C (π₀ i j)) (σ x)
        (deformedConn φ (fun _ i j ↦ C (π₀ i j)) τ x l) +
      symplecticStar (fun i j ↦ C (π₀ i j))
        (deformedConn φ (fun _ i j ↦ C (π₀ i j)) σ x l) (τ x)) =
      PowerSeries.X * symplecticStar P₀ (σ x) (baseDerivPS l τ x) +
        symplecticStar P₀ (σ x) (symplecticStar P₀ H (τ x) - symplecticStar P₀ (τ x) H) +
        (PowerSeries.X * symplecticStar P₀ (baseDerivPS l σ x) (τ x) +
          symplecticStar P₀ (symplecticStar P₀ H (σ x) - symplecticStar P₀ (σ x) H) (τ x)) := by
    rw [mul_add, ← symplecticStar_X_mul_right P₀, ← symplecticStar_X_mul_left P₀,
      X_mul_deformedConn_eq_const φ hπ_skew hω_skew hinv hpres τ x l,
      X_mul_deformedConn_eq_const φ hπ_skew hω_skew hinv hpres σ x l,
      symplecticStar_add_right, symplecticStar_add_left,
      symplecticStar_X_mul_right, symplecticStar_X_mul_left]
  have hsub_R : ∀ a b c : PowerSeries (MvPowerSeries ι ℝ),
      symplecticStar P₀ a (b - c) = symplecticStar P₀ a b - symplecticStar P₀ a c := by
    intro a b c; apply eq_sub_of_add_eq
    rw [← symplecticStar_add_right, sub_add_cancel]
  have hsub_L : ∀ a b c : PowerSeries (MvPowerSeries ι ℝ),
      symplecticStar P₀ (a - b) c = symplecticStar P₀ a c - symplecticStar P₀ b c := by
    intro a b c; apply eq_sub_of_add_eq
    rw [← symplecticStar_add_left, sub_add_cancel]
  rw [hLHS, hRHS, hsub_R, hsub_L,
    symplecticStar_assoc_const π₀ H (σ x) (τ x),
    symplecticStar_assoc_const π₀ (σ x) H (τ x),
    symplecticStar_assoc_const π₀ (σ x) (τ x) H]
  abel

private lemma bivectorContract_two_add_hamiltonians (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (x : ι → ℝ) (a b : ι) (n : ℕ) :
    bivectorContract (n + 2) (fun i j ↦ C (π₀ i j))
        (symplecticHamiltonian φ ω₀ x a) (symplecticHamiltonian φ ω₀ x b) =
      -∑ k : ι, ∑ l : ι, ∑ I : Fin n → ι, ∑ J : Fin n → ι,
        (∏ r : Fin n, C (π₀ (I r) (J r))) *
          pderiv (R := ℝ) l (iterPDerivFin n I (grothendieckR φ x a k)) *
          pderiv (R := ℝ) k (iterPDerivFin n J (grothendieckR φ x b l)) := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let Ha := symplecticHamiltonian φ ω₀ x a
  let Hb := symplecticHamiltonian φ ω₀ x b
  have hstep1 : bivectorContract (n + 2) P₀ Ha Hb =
      ∑ k : ι, bivectorContract (n + 1) P₀ (grothendieckR φ x a k) (pderiv (R := ℝ) k Hb) := by
    rw [bivectorContract_succ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [bivectorContract_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hsw : (∑ i : ι, ∑ J : Fin (n + 1) → ι, P₀ i k *
        ((∏ r : Fin (n + 1), P₀ (I r) (J r)) * iterPDerivFin (n + 1) I (pderiv (R := ℝ) i Ha) *
          iterPDerivFin (n + 1) J (pderiv (R := ℝ) k Hb))) =
        ∑ J : Fin (n + 1) → ι, ∑ i : ι, P₀ i k *
          ((∏ r : Fin (n + 1), P₀ (I r) (J r)) * iterPDerivFin (n + 1) I (pderiv (R := ℝ) i Ha) *
            iterPDerivFin (n + 1) J (pderiv (R := ℝ) k Hb)) := Finset.sum_comm
    rw [hsw]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    calc (∑ i : ι, P₀ i k * ((∏ r : Fin (n + 1), P₀ (I r) (J r)) *
          iterPDerivFin (n + 1) I (pderiv (R := ℝ) i Ha) *
          iterPDerivFin (n + 1) J (pderiv (R := ℝ) k Hb)))
        = (∏ r : Fin (n + 1), P₀ (I r) (J r)) *
            (∑ i : ι, iterPDerivFin (n + 1) I (C (π₀ i k) * pderiv (R := ℝ) i Ha)) *
            iterPDerivFin (n + 1) J (pderiv (R := ℝ) k Hb) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iterPDerivFin_C_mul]; dsimp only [P₀]; ring
      _ = _ := by
          rw [← iterPDerivFin_sum Finset.univ,
            sum_pi_pderiv_symplecticHamiltonian φ hπ_skew hω_skew hinv hpres]
  rw [hstep1, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bivectorContract_succ, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [bivectorContract_def]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  have hsw1 : (∑ j : ι, ∑ I : Fin n → ι, ∑ J : Fin n → ι, P₀ l j *
      ((∏ r : Fin n, P₀ (I r) (J r)) *
        iterPDerivFin n I (pderiv (R := ℝ) l (grothendieckR φ x a k)) *
        iterPDerivFin n J (pderiv (R := ℝ) j (pderiv (R := ℝ) k Hb)))) =
      ∑ I : Fin n → ι, ∑ J : Fin n → ι, ∑ j : ι, P₀ l j *
        ((∏ r : Fin n, P₀ (I r) (J r)) *
          iterPDerivFin n I (pderiv (R := ℝ) l (grothendieckR φ x a k)) *
          iterPDerivFin n J (pderiv (R := ℝ) j (pderiv (R := ℝ) k Hb))) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hsw1]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hnegR : (∑ j : ι, C (π₀ l j) * pderiv (R := ℝ) j Hb) = -grothendieckR φ x b l := by
    rw [← sum_pi_pderiv_symplecticHamiltonian φ hπ_skew hω_skew hinv hpres x b l,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hπ_skew l j, map_neg]; ring
  calc (∑ j : ι, P₀ l j * ((∏ r : Fin n, P₀ (I r) (J r)) *
        iterPDerivFin n I (pderiv (R := ℝ) l (grothendieckR φ x a k)) *
        iterPDerivFin n J (pderiv (R := ℝ) j (pderiv (R := ℝ) k Hb))))
      = (∏ r : Fin n, P₀ (I r) (J r)) *
          pderiv (R := ℝ) l (iterPDerivFin n I (grothendieckR φ x a k)) *
          pderiv (R := ℝ) k (∑ j : ι, iterPDerivFin n J (C (π₀ l j) * pderiv (R := ℝ) j Hb)) := by
        rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [iterPDerivFin_C_mul, pderiv_iterPDerivFin n I l, Derivation.leibniz, pderiv_C,
          smul_zero, add_zero, smul_eq_mul, pderiv_iterPDerivFin n J k, pderiv_comm j k]
        dsimp only [P₀]; ring
    _ = -((∏ r : Fin n, P₀ (I r) (J r)) *
          pderiv (R := ℝ) l (iterPDerivFin n I (grothendieckR φ x a k)) *
          pderiv (R := ℝ) k (iterPDerivFin n J (grothendieckR φ x b l))) := by
        rw [← iterPDerivFin_sum Finset.univ, hnegR]
        have hiter_neg : iterPDerivFin n J (-grothendieckR φ x b l) =
            -iterPDerivFin n J (grothendieckR φ x b l) := by
          simpa using iterPDerivFin_smul n J (-1 : ℝ) (grothendieckR φ x b l)
        rw [hiter_neg, map_neg, mul_neg]

/-- Moyal bracket identity relating the two-Hamiltonian bracket `[2H_a, 2H_b]_⋆` and the base
commutator of Hamiltonians to the symplectic form and Weyl curvature
`-ħ^2 F^{\mathrm{raw}}_{ab}`. -/
theorem starBracket_hamiltonian_const (φ : FormalExpMap ι) {π₀ ω₀ : ι → ι → ℝ}
    (hπ_skew : ∀ i j, π₀ j i = -π₀ i j) (hω_skew : ∀ i j, ω₀ j i = -ω₀ i j)
    (hinv : ∀ i j, ∑ k : ι, π₀ i k * ω₀ k j = if i = j then 1 else 0)
    (hpres : ∀ x i j, pullbackBivector φ (fun _ ↦ π₀) x i j = C (π₀ i j))
    (x : ι → ℝ) (a b : ι) :
    (2 : ℝ) • PowerSeries.X *
        PowerSeries.C (baseDeriv a (fun y ↦ symplecticHamiltonian φ ω₀ y b) x -
          baseDeriv b (fun y ↦ symplecticHamiltonian φ ω₀ y a) x) +
      (symplecticStar (fun i j ↦ C (π₀ i j))
          (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x a))
          (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x b)) -
        symplecticStar (fun i j ↦ C (π₀ i j))
          (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x b))
          (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x a))) =
      PowerSeries.C (C (-2 * ω₀ a b)) * PowerSeries.X -
        PowerSeries.X ^ 2 * weylCurv φ (fun _ i j ↦ C (π₀ i j)) x a b := by
  let P₀ : ι → ι → MvPowerSeries ι ℝ := fun i j ↦ C (π₀ i j)
  let Ha := fun y ↦ symplecticHamiltonian φ ω₀ y a
  let Hb := fun y ↦ symplecticHamiltonian φ ω₀ y b
  have h1_const : baseDeriv a Hb x - baseDeriv b Ha x +
      ∑ r : ι, ∑ s : ι, C (π₀ r s) * pderiv (R := ℝ) r (Ha x) * pderiv (R := ℝ) s (Hb x) =
      C (-ω₀ a b) := by
    let F : MvPowerSeries ι ℝ := baseDeriv a Hb x - baseDeriv b Ha x +
      ∑ r : ι, ∑ s : ι, C (π₀ r s) * pderiv (R := ℝ) r (Ha x) * pderiv (R := ℝ) s (Hb x)
    have hpd0 : ∀ c : ι, pderiv (R := ℝ) c F = 0 := fun c ↦ by
      have hbd_pd : ∀ u v : ι, pderiv (R := ℝ) c
          (baseDeriv u (fun y ↦ symplecticHamiltonian φ ω₀ y v) x) =
          ∑ k : ι, C (-ω₀ c k) * baseDeriv u (fun y ↦ grothendieckR φ y v k) x := fun u v ↦ by
        have hba : baseDeriv u (fun y ↦ pderiv (R := ℝ) c (symplecticHamiltonian φ ω₀ y v)) x =
            pderiv (R := ℝ) c (baseDeriv u (fun y ↦ symplecticHamiltonian φ ω₀ y v) x) := by
          ext α; simp only [coeff_baseDeriv, coeff_pderiv]
          rw [fderiv_mul_const ((smooth_coeff_symplecticHamiltonian φ ω₀ v
            (α + Finsupp.single c 1)).differentiable (by simp) x), smul_apply, smul_eq_mul,
            mul_comm]
        rw [← hba]
        simp_rw [pderiv_symplecticHamiltonian φ hπ_skew hω_skew hinv hpres]
        ext α; simp only [coeff_baseDeriv, map_sum, coeff_C_mul]
        have hsum_fn : (fun y ↦ ∑ m : ι, (-ω₀ c m) * coeff α (grothendieckR φ y v m)) =
            ∑ m : ι, fun y ↦ (-ω₀ c m) * coeff α (grothendieckR φ y v m) := by ext y; simp
        rw [hsum_fn, fderiv_sum fun m _ ↦ ((smooth_coeff_grothendieckR φ v m α).differentiable
          (by simp) x).const_mul _, sum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [fderiv_const_mul ((smooth_coeff_grothendieckR φ v m α).differentiable (by simp) x),
          smul_apply, smul_eq_mul]
      have hprod_right : ∀ u v : ι,
          (∑ r : ι, ∑ s : ι, C (π₀ r s) * pderiv (R := ℝ) r (symplecticHamiltonian φ ω₀ x u) *
            pderiv (R := ℝ) c (pderiv (R := ℝ) s (symplecticHamiltonian φ ω₀ x v))) =
          ∑ k : ι, C (-ω₀ c k) * ∑ m : ι, grothendieckR φ x u m *
            pderiv (R := ℝ) m (grothendieckR φ x v k) := fun u v ↦ by
        have hpd : ∀ s : ι, pderiv (R := ℝ) c (pderiv (R := ℝ) s (symplecticHamiltonian φ ω₀ x v)) =
            ∑ k : ι, C (-ω₀ c k) * pderiv (R := ℝ) s (grothendieckR φ x v k) := fun s ↦ by
          rw [pderiv_comm c s, pderiv_symplecticHamiltonian φ hπ_skew hω_skew hinv hpres]
          simp [Derivation.leibniz]
        have hs1 : ∀ r s : ι, (∑ m : ι, C (π₀ r s) * (C (-ω₀ r m) * grothendieckR φ x u m) *
            ∑ k : ι, C (-ω₀ c k) * pderiv (R := ℝ) s (grothendieckR φ x v k)) =
            ∑ k : ι, C (-ω₀ c k) * ∑ m : ι, C (π₀ r s) * (C (-ω₀ r m) * grothendieckR φ x u m) *
              pderiv (R := ℝ) s (grothendieckR φ x v k) := fun r s ↦ by
          rw [Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
        have hswap_rs : ∀ s k : ι, (∑ r : ι, ∑ m : ι, C (π₀ r s) *
            (C (-ω₀ r m) * grothendieckR φ x u m) * pderiv (R := ℝ) s (grothendieckR φ x v k)) =
            ∑ m : ι, (∑ r : ι, C (π₀ r s) * C (-ω₀ r m)) * grothendieckR φ x u m *
              pderiv (R := ℝ) s (grothendieckR φ x v k) := fun s k ↦ by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        simp_rw [hpd, pderiv_symplecticHamiltonian φ hπ_skew hω_skew hinv hpres]
        calc (∑ r : ι, ∑ s : ι, C (π₀ r s) * (∑ m : ι, C (-ω₀ r m) * grothendieckR φ x u m) *
              ∑ k : ι, C (-ω₀ c k) * pderiv (R := ℝ) s (grothendieckR φ x v k))
            = ∑ r : ι, ∑ s : ι, ∑ m : ι, C (π₀ r s) * (C (-ω₀ r m) * grothendieckR φ x u m) *
                ∑ k : ι, C (-ω₀ c k) * pderiv (R := ℝ) s (grothendieckR φ x v k) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              rw [show C (π₀ r s) * (∑ m : ι, C (-ω₀ r m) * grothendieckR φ x u m) =
                  ∑ m : ι, C (π₀ r s) * (C (-ω₀ r m) * grothendieckR φ x u m) from
                Finset.mul_sum _ _ _, Finset.sum_mul]
          _ = ∑ r : ι, ∑ s : ι, ∑ k : ι, C (-ω₀ c k) * ∑ m : ι,
                C (π₀ r s) * (C (-ω₀ r m) * grothendieckR φ x u m) *
                  pderiv (R := ℝ) s (grothendieckR φ x v k) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ hs1 r s
          _ = ∑ k : ι, C (-ω₀ c k) * ∑ s : ι, ∑ m : ι, (∑ r : ι, C (π₀ r s) * C (-ω₀ r m)) *
                grothendieckR φ x u m * pderiv (R := ℝ) s (grothendieckR φ x v k) := by
              rw [Finset.sum_comm]
              have hr1 : ∀ s : ι, (∑ r : ι, ∑ k : ι, C (-ω₀ c k) * ∑ m : ι, C (π₀ r s) *
                  (C (-ω₀ r m) * grothendieckR φ x u m) *
                    pderiv (R := ℝ) s (grothendieckR φ x v k)) =
                  ∑ k : ι, C (-ω₀ c k) * ∑ r : ι, ∑ m : ι, C (π₀ r s) *
                    (C (-ω₀ r m) * grothendieckR φ x u m) *
                    pderiv (R := ℝ) s (grothendieckR φ x v k) := fun s ↦ by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
              rw [Finset.sum_congr rfl fun s _ ↦ hr1 s, Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.mul_sum]
              exact congrArg (C (-ω₀ c k) * ·) (Finset.sum_congr rfl fun s _ ↦ hswap_rs s k)
          _ = ∑ k : ι, C (-ω₀ c k) * ∑ m : ι, grothendieckR φ x u m *
                pderiv (R := ℝ) m (grothendieckR φ x v k) := by
              refine Finset.sum_congr rfl fun k _ ↦ congrArg (C (-ω₀ c k) * ·) ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hd_sm : ∀ s : ι, (∑ r : ι, C (π₀ r s) * C (-ω₀ r m)) =
                  if s = m then (1 : MvPowerSeries ι ℝ) else 0 := fun s ↦ by
                simp_rw [← map_mul, ← map_sum]
                rw [show (∑ r : ι, π₀ r s * (-ω₀ r m)) = ∑ r : ι, π₀ s r * ω₀ r m from
                  Finset.sum_congr rfl fun r _ ↦ by rw [hπ_skew r s, hω_skew m r]; ring, hinv s m]
                split_ifs <;> simp
              simp_rw [hd_sm]
              rw [Finset.sum_eq_single m (fun s _ hsm ↦ by simp [hsm]) (fun hm ↦ by simp at hm)]
              simp
      have hprod_left :
          (∑ r : ι, ∑ s : ι, C (π₀ r s) * pderiv (R := ℝ) s (Hb x) *
            pderiv (R := ℝ) c (pderiv (R := ℝ) r (Ha x))) =
          -∑ k : ι, C (-ω₀ c k) * ∑ m : ι, grothendieckR φ x b m *
            pderiv (R := ℝ) m (grothendieckR φ x a k) := by
        rw [← hprod_right b a, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hπ_skew s r, map_neg]; ring
      have hprod_pd : pderiv (R := ℝ) c (∑ r : ι, ∑ s : ι, C (π₀ r s) *
          pderiv (R := ℝ) r (Ha x) * pderiv (R := ℝ) s (Hb x)) =
          ∑ k : ι, C (-ω₀ c k) * ∑ m : ι, (grothendieckR φ x a m *
            pderiv (R := ℝ) m (grothendieckR φ x b k) -
            grothendieckR φ x b m * pderiv (R := ℝ) m (grothendieckR φ x a k)) := by
        simp only [map_sum, Derivation.leibniz, pderiv_C, mul_zero, add_zero, smul_eq_mul]
        have hs : (∑ x_1 : ι, ∑ x_2 : ι, (C (π₀ x_1 x_2) * pderiv (R := ℝ) x_1 (Ha x) *
            pderiv (R := ℝ) c (pderiv (R := ℝ) x_2 (Hb x)) +
            pderiv (R := ℝ) x_2 (Hb x) * (C (π₀ x_1 x_2) *
              pderiv (R := ℝ) c (pderiv (R := ℝ) x_1 (Ha x))))) =
            (∑ r : ι, ∑ s : ι, C (π₀ r s) * pderiv (R := ℝ) r (Ha x) *
              pderiv (R := ℝ) c (pderiv (R := ℝ) s (Hb x))) +
            (∑ r : ι, ∑ s : ι, C (π₀ r s) * pderiv (R := ℝ) s (Hb x) *
              pderiv (R := ℝ) c (pderiv (R := ℝ) r (Ha x))) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        rw [hs, hprod_right a b, hprod_left, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      calc pderiv (R := ℝ) c F
          = pderiv (R := ℝ) c (baseDeriv a Hb x) - pderiv (R := ℝ) c (baseDeriv b Ha x) +
              pderiv (R := ℝ) c (∑ r : ι, ∑ s : ι, C (π₀ r s) *
                pderiv (R := ℝ) r (Ha x) * pderiv (R := ℝ) s (Hb x)) := by
            simp only [F, map_add, map_sub]
        _ = ∑ k : ι, C (-ω₀ c k) * grothendieckCurvature φ x a b k := by
            rw [hbd_pd a b, hbd_pd b a, hprod_pd, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [grothendieckCurvature_def]; ring
        _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [grothendieckCurvature_eq_zero, mul_zero]
    have hconstF : constantCoeff F = -ω₀ a b := by
      have hbd0 : ∀ u v, constantCoeff (baseDeriv u (fun y ↦ symplecticHamiltonian φ ω₀ y v) x) =
          0 := fun u v ↦ by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_baseDeriv]
        rw [show (fun y ↦ coeff (0 : ι →₀ ℕ) (symplecticHamiltonian φ ω₀ y v)) = 0 from
          funext fun y ↦ by
            simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_symplecticHamiltonian]]
        simp
      have hpd0_at : ∀ u r, constantCoeff (pderiv (R := ℝ) r (symplecticHamiltonian φ ω₀ x u)) =
          ω₀ r u := fun u r ↦ by
        rw [pderiv_symplecticHamiltonian φ hπ_skew hω_skew hinv hpres]
        simp only [map_sum, map_mul, constantCoeff_C, constantCoeff_grothendieckR]
        rw [Finset.sum_eq_single u (fun m _ hmu ↦ by simp [hmu]) (fun hu ↦ by simp at hu)]
        simp
      dsimp only [F, Ha, Hb]
      simp only [map_add, map_sub, map_sum, map_mul, constantCoeff_C, hbd0, hpd0_at,
        sub_self, zero_add]
      have hsum_r : ∀ r : ι, (∑ s : ι, π₀ r s * ω₀ r a * ω₀ s b) =
          (if r = b then 1 else 0) * ω₀ r a := fun r ↦ by
        calc (∑ s : ι, π₀ r s * ω₀ r a * ω₀ s b)
            = (∑ s : ι, π₀ r s * ω₀ s b) * ω₀ r a := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
          _ = (if r = b then 1 else 0) * ω₀ r a := by rw [hinv r b]
      simp only [hsum_r]
      rw [Finset.sum_eq_single b (fun r _ hrb ↦ by simp [hrb]) (fun hb ↦ by simp at hb)]
      simp [hω_skew b a]
    ext α; induction α using WellFoundedLT.induction with
    | ind α _ =>
      by_cases hα0 : α = 0
      · subst hα0; dsimp only [F, Ha, Hb] at hconstF
        rw [coeff_zero_eq_constantCoeff_apply]; exact hconstF
      · obtain ⟨c, hc⟩ := Finsupp.ne_iff.mp hα0
        have hpc := congrArg (coeff (α - Finsupp.single c 1)) (hpd0 c)
        rw [map_zero, coeff_pderiv, Finsupp.sub_add_single_one_cancel hc, Finsupp.coe_tsub,
          Pi.sub_apply, Finsupp.single_eq_same] at hpc
        have hcpos : (0 : ℝ) < ((α c - 1 : ℕ) : ℝ) + 1 := by positivity
        have hc0 : coeff α F = 0 := (mul_eq_zero.mp hpc).resolve_right hcpos.ne'
        dsimp only [F, Ha, Hb] at hc0
        rw [hc0, coeff_C_of_ne_zero hα0]
  have hX2 : ∀ (f : PowerSeries (MvPowerSeries ι ℝ)) (n : ℕ),
      PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff n f := fun f n ↦ by
    simp
  have hX2_lt : ∀ (f : PowerSeries (MvPowerSeries ι ℝ)) {k : ℕ}, k < 2 →
      PowerSeries.coeff k (PowerSeries.X ^ 2 * f) = 0 := fun f k hk ↦ by
    rw [PowerSeries.coeff_X_pow_mul']; simp [show ¬ (2 ≤ k) by omega]
  apply PowerSeries.ext; intro n; rcases n with _ | _ | m
  · simp only [map_add, map_sub, smul_mul_assoc, PowerSeries.coeff_smul, coeff_zero_symplecticStar,
      PowerSeries.coeff_zero_C, hX2_lt _ (by decide : 0 < 2), sub_zero]
    have hz1 : PowerSeries.coeff 0 (PowerSeries.X *
        (PowerSeries.C (baseDeriv a Hb x) - PowerSeries.C (baseDeriv b Ha x))) = 0 := by
      rw [PowerSeries.coeff_mul]; simp
    dsimp only [Ha, Hb] at hz1
    rw [hz1, smul_zero, zero_add]
    have hz2 : PowerSeries.coeff 0
        (PowerSeries.C (C (-2 * ω₀ a b) : MvPowerSeries ι ℝ) * PowerSeries.X) = 0 := by
      rw [PowerSeries.coeff_mul]; simp
    rw [hz2]; ring
  · have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    simp only [map_add, map_sub, smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_C, ha1,
      Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), ↓reduceIte, one_ne_zero, zero_mul, mul_zero,
      one_mul, mul_one, add_zero, zero_add, hX2_lt _ (by omega : 1 < 2), sub_zero]
    have h2Ha : (2 : ℕ) • Ha x = (2 : ℝ) • Ha x := by ext α; simp [two_smul]
    have h2Hb : (2 : ℕ) • Hb x = (2 : ℝ) • Hb x := by ext α; simp [two_smul]
    have hsub1 : PowerSeries.coeff 1 (symplecticStar (fun i j ↦ C (π₀ i j))
          (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x a))
          (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x b))) -
        PowerSeries.coeff 1 (symplecticStar (fun i j ↦ C (π₀ i j))
          (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x b))
          (PowerSeries.C (2 • symplecticHamiltonian φ ω₀ x a))) =
        (2 : ℝ) • ∑ i : ι, ∑ j : ι, C (π₀ i j) *
          pderiv (R := ℝ) i (Ha x) * pderiv (R := ℝ) j (Hb x) := by
      rw [← map_sub, coeff_one_symplecticStar_sub (fun i j ↦ by rw [hπ_skew i j, map_neg])]
      simp only [PowerSeries.coeff_zero_C]
      change (1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι, P₀ i j *
        pderiv (R := ℝ) i ((2 : ℕ) • Ha x) * pderiv (R := ℝ) j ((2 : ℕ) • Hb x) = _
      rw [h2Ha, h2Hb]
      simp_rw [Derivation.map_smul, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, smul_smul]
      norm_num [P₀]
    rw [hsub1, show (2 : ℝ) • (baseDeriv a (fun y ↦ symplecticHamiltonian φ ω₀ y b) x -
        baseDeriv b (fun y ↦ symplecticHamiltonian φ ω₀ y a) x) =
        (2 : ℝ) • (baseDeriv a Hb x - baseDeriv b Ha x) from rfl, ← smul_add, h1_const]
    ext α; simp only [coeff_smul, coeff_C]; split_ifs <;> ring
  · simp only [map_add, map_sub, hX2]
    have h1 : PowerSeries.coeff (m + 1 + 1)
        ((2 : ℝ) • PowerSeries.X *
          (PowerSeries.C (baseDeriv a (fun y ↦ symplecticHamiltonian φ ω₀ y b) x) -
            PowerSeries.C (baseDeriv b (fun y ↦ symplecticHamiltonian φ ω₀ y a) x))) = 0 := by
      rw [smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
        Finset.sum_eq_zero fun p hp ↦ ?_, smul_zero]
      have hp1 : p.1 ≠ 1 ∨ p.2 ≠ 0 := by have h := Finset.mem_antidiagonal.mp hp; omega
      rcases hp1 with h | h <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_C, h]
    have h2 : PowerSeries.coeff (m + 1 + 1)
        (PowerSeries.C (C (-2 * ω₀ a b) : MvPowerSeries ι ℝ) * PowerSeries.X) = 0 := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_zero fun p hp ↦ ?_]
      have hp1 : p.1 ≠ 0 ∨ p.2 ≠ 1 := by have h := Finset.mem_antidiagonal.mp hp; omega
      rcases hp1 with h | h <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_C, h]
    have h2a : (2 : ℕ) • symplecticHamiltonian φ ω₀ x a =
        (2 : ℝ) • symplecticHamiltonian φ ω₀ x a := by ext α; simp [two_smul]
    have h2b : (2 : ℕ) • symplecticHamiltonian φ ω₀ x b =
        (2 : ℝ) • symplecticHamiltonian φ ω₀ x b := by ext α; simp [two_smul]
    rw [h1, zero_add, h2, zero_sub, coeff_symplecticStar_C, coeff_symplecticStar_C,
      starBracket_coeff_const (m + 1 + 1) hπ_skew, h2a, h2b, bivectorContract_smul_left,
      bivectorContract_smul_right, smul_smul, smul_smul,
      bivectorContract_two_add_hamiltonians φ hπ_skew hω_skew hinv hpres x a b m, smul_neg,
      coeff_weylCurv, weylCurvTerm_eq_formula]
    congr 1; congr 1
    rw [show (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m by rw [pow_add]; simp,
      show 2 * (m + 2) = (2 * m + 2) + 2 by omega, pow_add]
    have hne : (2 : ℝ) ^ (2 * m + 2) * ((m + 2).factorial : ℝ) ≠ 0 := by positivity
    norm_num; field_simp [hne]; ring

end SymplecticConnection

end Papers.arxiv_1912_08742
