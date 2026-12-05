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

import Mathlib.Data.Matrix.Block

/-!
# Cotangent Bundle Lift and Formal Symplectomorphism Property

Cotangent bundle lift symplectomorphism identities for the canonical Darboux Poisson structure and
degree bounds on the lifted Grothendieck connection coefficients `R̄`, corresponding to Section 3.5
of Moshayedi and Musio (`arXiv:1912.08742v2`).

## Main declarations

- `darbouxPoissonMatrix`, `darbouxPoissonMatrix_def`, `darbouxPoissonMatrix_apply`.
- `fiberJacobian_cotangentLift_darbouxPoisson`,
  `fiberJacobianInv_cotangentLift_darbouxPoisson`,
  `cotangentLift_preserves_darbouxPoisson`.
- `grothendieckR_cotangentLift_hasFiberDegZero_inl`.

## Source correspondence

Corresponds to `Kontsevich_weights.tex` (`arXiv:1912.08742v2`), Section 3.5 (Eqs. `(106)`–`(107)`,
lines `1656–1668`). Formalization notes: none.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_08742

open MvPowerSeries

/-- Power-series matrix representing the canonical Darboux Poisson bivector. -/
@[expose] def darbouxPoissonMatrix (d : ℕ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (MvPowerSeries (Fin d ⊕ Fin d) ℝ) :=
  Matrix.of fun i j ↦ C (darbouxPoisson d i j)

theorem darbouxPoissonMatrix_def (d : ℕ) :
    darbouxPoissonMatrix d = Matrix.of fun i j ↦ C (darbouxPoisson d i j) := by rfl

@[simp] theorem darbouxPoissonMatrix_apply (d : ℕ) (i j : Fin d ⊕ Fin d) :
    darbouxPoissonMatrix d i j = C (darbouxPoisson d i j) := by rfl

private lemma darbouxPoisson_inl_inr' (d : ℕ) (a b : Fin d) :
    darbouxPoisson d (Sum.inl a) (Sum.inr b) = if a = b then 1 else 0 := rfl

private lemma darbouxPoisson_inr_inl' (d : ℕ) (a b : Fin d) :
    darbouxPoisson d (Sum.inr a) (Sum.inl b) = if a = b then -1 else 0 := rfl

private lemma darbouxPoissonMatrix_eq_fromBlocks (d : ℕ) : darbouxPoissonMatrix d =
    Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d ⊕ Fin d) ℝ)) 1 (-1) 0 := by
  apply Matrix.ext; intro i j; cases i <;> cases j <;>
    simp only [darbouxPoissonMatrix_apply, darbouxPoisson_inl_inl, darbouxPoisson_inl_inr',
      darbouxPoisson_inr_inl', darbouxPoisson_inr_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, map_zero]
  · split_ifs <;> simp
  · split_ifs <;> simp

private lemma notMem_range_inl {d : ℕ} {α : Fin d ⊕ Fin d →₀ ℕ} {m : Fin d}
    (hm : α (Sum.inr m) ≠ 0) :
    α ∉ Set.range (Finsupp.mapDomain (Sum.inl : Fin d → Fin d ⊕ Fin d)) := by
  rintro ⟨β, hβ⟩; have h0 := congrArg (fun γ : Fin d ⊕ Fin d →₀ ℕ ↦ γ (Sum.inr m)) hβ
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h0; exact hm h0.symm

private lemma pderiv_rename_inl {d : ℕ} (σ : MvPowerSeries (Fin d) ℝ) (b : Fin d) :
    pderiv (R := ℝ) (Sum.inl b) (rename (Sum.inl : Fin d → Fin d ⊕ Fin d) σ) =
      rename Sum.inl (pderiv (R := ℝ) b σ) := by
  let e : Fin d ↪ Fin d ⊕ Fin d := ⟨Sum.inl, Sum.inl_injective⟩
  ext α; by_cases hex : ∃ m : Fin d, α (Sum.inr m) ≠ 0
  · obtain ⟨m, hm⟩ := hex
    have hm1 : ((α + Finsupp.single (Sum.inl b) 1 : Fin d ⊕ Fin d →₀ ℕ) (Sum.inr m)) ≠ 0 := by
      simpa using hm
    rw [coeff_pderiv, coeff_rename_eq_zero Sum.inl _ (notMem_range_inl hm1), zero_mul,
      coeff_rename_eq_zero Sum.inl _ (notMem_range_inl hm)]
  · push Not at hex; let β : Fin d →₀ ℕ := α.comapDomain Sum.inl Sum.inl_injective.injOn
    have hα : Finsupp.embDomain e β = α := by
      ext r; cases r with
      | inl a =>
        change (Finsupp.embDomain e β) (e a) = α (Sum.inl a); rw [Finsupp.embDomain_apply]; simp [β]
      | inr a => rw [hex a, Finsupp.embDomain_of_notMem_range _ _ _ (by simp [e])]
    have hαb : Finsupp.embDomain e (β + Finsupp.single b 1) = α + Finsupp.single (Sum.inl b) 1 := by
      rw [Finsupp.embDomain_add, hα, Finsupp.embDomain_single]; rfl
    change coeff α (pderiv (R := ℝ) (Sum.inl b) (rename e σ)) =
      coeff α (rename e (pderiv (R := ℝ) b σ))
    rw [coeff_pderiv, ← hαb, coeff_embDomain_rename, show α (Sum.inl b) = β b by simp [β], ← hα,
      coeff_embDomain_rename, coeff_pderiv]

private lemma pderiv_inr_rename_inl {d : ℕ} (σ : MvPowerSeries (Fin d) ℝ) (b : Fin d) :
    pderiv (R := ℝ) (Sum.inr b) (rename (Sum.inl : Fin d → Fin d ⊕ Fin d) σ) = 0 := by
  refine (?_ : HasFiberDegZero (Sum.isRight : Fin d ⊕ Fin d → Bool) (rename Sum.inl σ)).pderiv_P rfl
  intro α hα; have hex : ∃ m : Fin d, α (Sum.inr m) ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h0 : (∑ i : Fin d ⊕ Fin d, if i.isRight then α i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by cases i <;> simp [hnone]
    omega
  obtain ⟨m, hm⟩ := hex; exact coeff_rename_eq_zero Sum.inl _ (notMem_range_inl hm)

/-- Fiber Jacobian symplectomorphism identity `J * Π * Jᵀ = Π` for `cotangentLift φ`. -/
theorem fiberJacobian_cotangentLift_darbouxPoisson {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) : fiberJacobian (cotangentLift φ) x * darbouxPoissonMatrix d *
      (fiberJacobian (cotangentLift φ) x).transpose = darbouxPoissonMatrix d := by
  let q : Fin d → ℝ := x ∘ Sum.inl
  let R_inl : MvPowerSeries (Fin d) ℝ →+* MvPowerSeries (Fin d ⊕ Fin d) ℝ :=
    (rename (R := ℝ) (Sum.inl : Fin d → Fin d ⊕ Fin d)).toRingHom
  let J := fiberJacobian (cotangentLift φ) x
  let A : Matrix (Fin d) (Fin d) _ := (fiberJacobian φ q).map R_inl
  let Ainv : Matrix (Fin d) (Fin d) _ := (fiberJacobianInv φ q).map R_inl
  let B : Matrix (Fin d) (Fin d) _ := fun a b ↦ J (Sum.inr a) (Sum.inl b)
  let D : Matrix (Fin d) (Fin d) _ := Ainv.transpose
  have hAAinv : A * Ainv = 1 := by
    dsimp only [A, Ainv]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, mul_fiberJacobianInv,
      map_one]
  have hAinvA : Ainv * A = 1 := by
    dsimp only [A, Ainv]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, fiberJacobianInv_mul,
      map_one]
  have hADt : A * D.transpose = 1 := by simpa [D] using hAAinv
  have hDAt : D * A.transpose = 1 := by
    rw [show D * A.transpose = (A * Ainv).transpose from by simp [D, Matrix.transpose_mul],
      hAAinv, Matrix.transpose_one]
  have hJ_blocks : J = Matrix.fromBlocks A 0 B D := by
    apply Matrix.ext; intro r s; cases r with
    | inl a => cases s with
      | inl b => simp [J, A, R_inl, q, fiberJacobian_apply, cotangentLift_series_inl,
          pderiv_rename_inl]
      | inr b => simp [J, fiberJacobian_apply, cotangentLift_series_inl, pderiv_inr_rename_inl]
    | inr a => cases s with
      | inl _ => rfl
      | inr b =>
        change pderiv (R := ℝ) (Sum.inr b) ((cotangentLift φ).series x (Sum.inr a)) =
          R_inl (fiberJacobianInv φ q b a)
        rw [cotangentLift_series_inr, map_sum]
        have hfac : ∀ m : Fin d, pderiv (R := ℝ) (Sum.inr b) (cotangentLiftInrFactor φ x m) =
            if m = b then 1 else 0 := fun m ↦ by
          rw [cotangentLiftInrFactor_apply]; simp [pderiv_X, Pi.single_apply, eq_comm]
        have hterm : ∀ m : Fin d, pderiv (R := ℝ) (Sum.inr b)
            (rename Sum.inl (fiberJacobianInv φ q m a) * cotangentLiftInrFactor φ x m) =
            if m = b then R_inl (fiberJacobianInv φ q m a) else 0 := fun m ↦ by
          rw [Derivation.leibniz, pderiv_inr_rename_inl, smul_zero, add_zero, smul_eq_mul, hfac m]
          split_ifs <;> simp [R_inl]
        rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ b)).elim]
  have hAtB_symm : (A.transpose * B).transpose = A.transpose * B := by
    apply Matrix.ext; intro b c; change (A.transpose * B) c b = (A.transpose * B) b c
    have hentry : ∀ u v : Fin d, (A.transpose * B) u v =
        (∑ m : Fin d, cotangentLiftInrFactor φ x m * (-∑ a : Fin d,
          R_inl (fiberJacobianInv φ q m a) *
            R_inl (pderiv (R := ℝ) v (pderiv (R := ℝ) u (φ.series q a))))) +
        ∑ k : Fin d, C (x (Sum.inr k) *
          constantCoeff (pderiv (R := ℝ) v (pderiv (R := ℝ) u (φ.series q k)))) := fun u v ↦ by
      change (∑ a : Fin d, A a u *
        pderiv (R := ℝ) (Sum.inl v) ((cotangentLift φ).series x (Sum.inr a))) = _
      have hp_inr : ∀ a : Fin d,
          pderiv (R := ℝ) (Sum.inl v) ((cotangentLift φ).series x (Sum.inr a)) =
          ∑ m : Fin d, (R_inl (pderiv (R := ℝ) v (fiberJacobianInv φ q m a)) *
            cotangentLiftInrFactor φ x m + R_inl (fiberJacobianInv φ q m a) *
              pderiv (R := ℝ) (Sum.inl v) (cotangentLiftInrFactor φ x m)) := fun a ↦ by
        rw [cotangentLift_series_inr, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Derivation.leibniz, pderiv_rename_inl]; simp [R_inl, q, smul_eq_mul, mul_comm, add_comm]
      have hlhs : (∑ a : Fin d, A a u *
          pderiv (R := ℝ) (Sum.inl v) ((cotangentLift φ).series x (Sum.inr a))) =
          (∑ m : Fin d, ∑ a : Fin d, A a u * (R_inl (pderiv (R := ℝ) v (fiberJacobianInv φ q m a)) *
            cotangentLiftInrFactor φ x m)) + ∑ m : Fin d, ∑ a : Fin d, A a u *
            (R_inl (fiberJacobianInv φ q m a) *
              pderiv (R := ℝ) (Sum.inl v) (cotangentLiftInrFactor φ x m)) := by
        calc _ = ∑ a : Fin d, ∑ m : Fin d, (A a u *
              (R_inl (pderiv (R := ℝ) v (fiberJacobianInv φ q m a)) *
                cotangentLiftInrFactor φ x m) + A a u * (R_inl (fiberJacobianInv φ q m a) *
                pderiv (R := ℝ) (Sum.inl v) (cotangentLiftInrFactor φ x m))) :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [hp_inr a, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ mul_add _ _ _
          _ = ∑ m : Fin d, ∑ a : Fin d, _ := Finset.sum_comm
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_add_distrib
      rw [hlhs]; congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hprod0 : pderiv (R := ℝ) v
            (∑ a : Fin d, fiberJacobianInv φ q m a * fiberJacobian φ q a u) = 0 := by
          rw [show (∑ a : Fin d, fiberJacobianInv φ q m a * fiberJacobian φ q a u) =
            (fiberJacobianInv φ q * fiberJacobian φ q) m u from rfl,
            fiberJacobianInv_mul, Matrix.one_apply]; split_ifs <;> simp
        rw [map_sum] at hprod0
        simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at hprod0
        have hmap := congrArg R_inl (eq_neg_of_add_eq_zero_right hprod0)
        simp only [map_sum, map_neg, map_mul, fiberJacobian_apply] at hmap
        calc (∑ a : Fin d, A a u * (R_inl (pderiv (R := ℝ) v (fiberJacobianInv φ q m a)) *
              cotangentLiftInrFactor φ x m))
            = cotangentLiftInrFactor φ x m * ∑ a : Fin d, R_inl (fiberJacobian φ q a u) *
                R_inl (pderiv (R := ℝ) v (fiberJacobianInv φ q m a)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by dsimp [A]; ring
          _ = _ := by simp only [fiberJacobian_apply] at hmap ⊢; rw [hmap]
      · have hsum2 : ∀ m : Fin d, (∑ a : Fin d, A a u * (R_inl (fiberJacobianInv φ q m a) *
            pderiv (R := ℝ) (Sum.inl v) (cotangentLiftInrFactor φ x m))) =
            (if m = u then 1 else 0) *
              pderiv (R := ℝ) (Sum.inl v) (cotangentLiftInrFactor φ x m) := fun m ↦ by
          have hinv_entry : (∑ a : Fin d, Ainv m a * A a u) = if m = u then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congrArg (fun M : Matrix (Fin d) (Fin d) _ ↦ M m u) hAinvA
          rw [← hinv_entry, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ ↦ by dsimp [Ainv]; ring
        rw [Finset.sum_congr rfl fun m _ ↦ hsum2 m]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          cotangentLiftInrFactor_apply]
        simp [pderiv_X, Pi.single_apply, q]
    rw [hentry c b, hentry b c]; simp_rw [pderiv_comm c b]
  rw [show fiberJacobian (cotangentLift φ) x = J from rfl, hJ_blocks,
    darbouxPoissonMatrix_eq_fromBlocks, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add,
    Matrix.transpose_zero, neg_mul, neg_zero]
  rw [hADt, hDAt]
  have hbl : -(D * B.transpose) + B * D.transpose = 0 := by
    have hsymm : B.transpose * A = A.transpose * B := by
      simpa [Matrix.transpose_mul] using hAtB_symm
    calc -(D * B.transpose) + B * D.transpose
        = -(D * B.transpose * (A * D.transpose)) + (D * A.transpose) * (B * D.transpose) := by
          rw [hADt, hDAt, Matrix.mul_one, Matrix.one_mul]
      _ = D * (A.transpose * B - B.transpose * A) * D.transpose := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hsymm, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  rw [hbl]

/-- Inverse fiber Jacobian symplectomorphism identity `J⁻¹ * Π * (J⁻¹)ᵀ = Π`. -/
theorem fiberJacobianInv_cotangentLift_darbouxPoisson {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) : fiberJacobianInv (cotangentLift φ) x * darbouxPoissonMatrix d *
      (fiberJacobianInv (cotangentLift φ) x).transpose = darbouxPoissonMatrix d := by
  let J := fiberJacobian (cotangentLift φ) x; let Jinv := fiberJacobianInv (cotangentLift φ) x
  have hJinvJ : Jinv * J = 1 := fiberJacobianInv_mul (cotangentLift φ) x
  have hJtJinvt : J.transpose * Jinv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hJinvJ, Matrix.transpose_one]
  calc Jinv * darbouxPoissonMatrix d * Jinv.transpose
      = Jinv * (J * darbouxPoissonMatrix d * J.transpose) * Jinv.transpose := by
        rw [fiberJacobian_cotangentLift_darbouxPoisson φ x]
    _ = (Jinv * J) * darbouxPoissonMatrix d * (J.transpose * Jinv.transpose) := by
        simp only [Matrix.mul_assoc]
    _ = darbouxPoissonMatrix d := by rw [hJinvJ, hJtJinvt, Matrix.one_mul, Matrix.mul_one]

/-- Entrywise symplectomorphism identity for `cotangentLift φ` on `darbouxPoisson d`. -/
theorem cotangentLift_preserves_darbouxPoisson {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (r s : Fin d ⊕ Fin d) :
    (∑ i : Fin d ⊕ Fin d, ∑ j : Fin d ⊕ Fin d, fiberJacobianInv (cotangentLift φ) x r i *
      fiberJacobianInv (cotangentLift φ) x s j * C (darbouxPoisson d i j)) =
      C (darbouxPoisson d r s) := by
  have hmat := congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) _ ↦ M r s)
    (fiberJacobianInv_cotangentLift_darbouxPoisson φ x)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, darbouxPoissonMatrix_apply,
    Finset.sum_mul] at hmat
  rw [← hmat, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasFiberDegZero_baseDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Bool}
    (l : ι) {σ : (ι → ℝ) → MvPowerSeries ι ℝ} (hσ : ∀ x', HasFiberDegZero P (σ x'))
    (x : ι → ℝ) : HasFiberDegZero P (baseDeriv l σ x) := fun α hα ↦ by
  rw [coeff_baseDeriv, show (fun x' ↦ MvPowerSeries.coeff α (σ x')) = 0 from
    funext fun x' ↦ hσ x' α hα]; simp

private lemma hasFiberDegZero_pderiv_inl_inl {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (a b : Fin d) :
    HasFiberDegZero Sum.isRight
      (fiberJacobian (cotangentLift φ) x (Sum.inl a) (Sum.inl b)) := fun α hα ↦ by
  rw [fiberJacobian_apply, cotangentLift_series_inl, pderiv_rename_inl]
  have h1 : ∀ β : Fin d ⊕ Fin d →₀ ℕ, 1 ≤ (∑ i : Fin d ⊕ Fin d, if i.isRight then β i else 0) →
      MvPowerSeries.coeff β (MvPowerSeries.rename (Sum.inl : Fin d → Fin d ⊕ Fin d)
        (pderiv (R := ℝ) b (φ.series (x ∘ Sum.inl) a))) = 0 := fun β hβ ↦ by
    have hex : ∃ m : Fin d, β (Sum.inr m) ≠ 0 := by
      by_contra hnone; push Not at hnone
      have h0 : (∑ i : Fin d ⊕ Fin d, if i.isRight then β i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by cases i <;> simp [hnone]
      omega
    obtain ⟨m, hm⟩ := hex
    exact MvPowerSeries.coeff_rename_eq_zero Sum.inl _ (notMem_range_inl hm)
  exact h1 α hα

/-- The base (`Sum.inl`) components `(R̄)^a_l` of the lifted Grothendieck connection have degree `0`
in the vertical fiber variables `p̄` (`Sum.isRight`). -/
theorem grothendieckR_cotangentLift_hasFiberDegZero_inl {d : ℕ} (φ : FormalExpMap (Fin d))
    (x : (Fin d ⊕ Fin d) → ℝ) (l : Fin d ⊕ Fin d) (a : Fin d) :
    HasFiberDegZero Sum.isRight (grothendieckR (cotangentLift φ) x l (Sum.inl a)) := by
  have hblock0 : ∀ r k : Fin d, fiberJacobian (cotangentLift φ) x (Sum.inl r) (Sum.inr k) = 0 :=
    fun r k ↦ (cotangentLift_hasFiberDegZero_inl φ x r).pderiv_P rfl
  have hJinv_inr : ∀ k : Fin d,
      fiberJacobianInv (cotangentLift φ) x (Sum.inl a) (Sum.inr k) = 0 := by
    let Φ := cotangentLift φ
    let J := fiberJacobian Φ x
    have hJ0 : ∀ r k : Fin d, J (Sum.inl r) (Sum.inr k) = 0 := hblock0
    have hmul : (fiberJacobianInv Φ x * J) = 1 := fiberJacobianInv_mul Φ x
    let D : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d ⊕ Fin d) ℝ) :=
      fun r s ↦ J (Sum.inr r) (Sum.inr s)
    have hD_cc : D.map MvPowerSeries.constantCoeff = 1 := by
      apply Matrix.ext; intro r s; rw [Matrix.map_apply]
      simpa [D, J, Matrix.one_apply] using congrArg
        (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦ M (Sum.inr r) (Sum.inr s))
        (constantCoeff_fiberJacobian Φ x)
    have hD_unit : IsUnit D.det := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hD_cc,
        Matrix.det_one]; exact isUnit_one
    have hrow : ∀ s : Fin d, ∑ k : Fin d,
        fiberJacobianInv Φ x (Sum.inl a) (Sum.inr k) * D k s = 0 := fun s ↦ by
      have hm := congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) _ ↦
        M (Sum.inl a) (Sum.inr s)) hmul
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at hm
      simp only [hJ0, mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply,
        reduceCtorEq, ↓reduceIte] at hm
      exact hm
    have hvec : (Matrix.vecMul (fun k ↦ fiberJacobianInv Φ x (Sum.inl a) (Sum.inr k)) D) = 0 :=
      funext hrow
    have hmul_inv := congrArg (fun v ↦ Matrix.vecMul v D⁻¹) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv D hD_unit, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hmul_inv
    exact fun k ↦ congrFun hmul_inv k
  have hinv_inl : ∀ k : Fin d,
      HasFiberDegZero Sum.isRight (fiberJacobianInv (cotangentLift φ) x (Sum.inl a) (Sum.inl k)) :=
    by
      let Φ := cotangentLift φ
      let J := fiberJacobian Φ x
      let A : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d ⊕ Fin d) ℝ) :=
        fun r s ↦ J (Sum.inl r) (Sum.inl s)
      have hA_cc : A.map MvPowerSeries.constantCoeff = 1 := by
        apply Matrix.ext; intro r s; rw [Matrix.map_apply]
        simpa [A, J, Matrix.one_apply] using congrArg
          (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦ M (Sum.inl r) (Sum.inl s))
          (constantCoeff_fiberJacobian Φ x)
      have hA_unit : IsUnit A.det := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hA_cc,
          Matrix.det_one]; exact isUnit_one
      have hmul_A : ∀ s : Fin d, ∑ k : Fin d,
          fiberJacobianInv Φ x (Sum.inl a) (Sum.inl k) * A k s = if a = s then 1 else 0 :=
        fun s ↦ by
          have hm := congrArg (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) _ ↦
            M (Sum.inl a) (Sum.inl s)) (fiberJacobianInv_mul Φ x)
          rw [Matrix.mul_apply, Fintype.sum_sum_type] at hm
          have hz : (∑ k : Fin d, fiberJacobianInv Φ x (Sum.inl a) (Sum.inr k) *
              J (Sum.inr k) (Sum.inl s)) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [hJinv_inr k, zero_mul]
          rw [hz, add_zero] at hm
          change ∑ k : Fin d, fiberJacobianInv Φ x (Sum.inl a) (Sum.inl k) * A k s = _
          simpa only [Matrix.one_apply, Sum.inl.injEq] using hm
      have hrow_eq : ∀ k : Fin d, fiberJacobianInv Φ x (Sum.inl a) (Sum.inl k) = A⁻¹ a k := by
        have h1 : Matrix.vecMul (fun k ↦ fiberJacobianInv Φ x (Sum.inl a) (Sum.inl k)) A =
            fun s ↦ (1 : Matrix (Fin d) (Fin d) _) a s := funext fun s ↦ by
          change dotProduct (fun k ↦ fiberJacobianInv Φ x (Sum.inl a) (Sum.inl k))
            (fun k ↦ A k s) = _
          simp only [dotProduct, hmul_A s, Matrix.one_apply]
        have h2 := congrArg (fun v ↦ Matrix.vecMul v A⁻¹) h1
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA_unit, Matrix.vecMul_one] at h2
        intro k
        have hk := congrFun h2 k
        change fiberJacobianInv Φ x (Sum.inl a) (Sum.inl k) =
          dotProduct (fun s ↦ (1 : Matrix (Fin d) (Fin d) _) a s) (fun s ↦ A⁻¹ s k) at hk
        simpa [dotProduct, Matrix.one_apply] using hk
      intro k
      change HasFiberDegZero Sum.isRight (fiberJacobianInv Φ x (Sum.inl a) (Sum.inl k))
      rw [hrow_eq k]
      intro α hα
      have hex : ∃ m : Fin d, α (Sum.inr m) ≠ 0 := by
        by_contra hnone; push Not at hnone
        have h0 : (∑ i : Fin d ⊕ Fin d, if i.isRight then α i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by cases i <;> simp [hnone]
        omega
      -- `A` is `rename Sum.inl (fiberJacobian φ (x ∘ Sum.inl))`, so `A⁻¹` is also `rename Sum.inl`
      have hA_ren : A = (fiberJacobian φ (x ∘ Sum.inl)).map
          (rename (R := ℝ) (Sum.inl : Fin d → Fin d ⊕ Fin d)).toRingHom := by
        apply Matrix.ext; intro r s
        simp [A, J, Φ, fiberJacobian_apply, cotangentLift_series_inl, pderiv_rename_inl]
      have hAinv_ren : A⁻¹ = (fiberJacobianInv φ (x ∘ Sum.inl)).map
          (rename (R := ℝ) (Sum.inl : Fin d → Fin d ⊕ Fin d)).toRingHom := by
        rw [hA_ren, fiberJacobianInv_def]
        refine Matrix.inv_eq_left_inv (by
          rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
            ← fiberJacobianInv_def, fiberJacobianInv_mul, map_one])
      rw [hAinv_ren, Matrix.map_apply]
      obtain ⟨m, hm⟩ := hex
      exact MvPowerSeries.coeff_rename_eq_zero Sum.inl _ (notMem_range_inl hm)
  rw [grothendieckR_apply]
  have hneg : ∀ σ : MvPowerSeries (Fin d ⊕ Fin d) ℝ,
      HasFiberDegZero Sum.isRight σ → HasFiberDegZero Sum.isRight (-σ) := fun σ hσ α hα ↦ by
    rw [map_neg, hσ α hα, neg_zero]
  refine hneg _ ?_
  rw [Fintype.sum_sum_type]
  have h2 : (∑ k : Fin d, fiberJacobianInv (cotangentLift φ) x (Sum.inl a) (Sum.inr k) *
      baseDeriv l (fun x' ↦ (cotangentLift φ).series x' (Sum.inr k)) x) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hJinv_inr k, zero_mul]
  rw [h2, add_zero]
  exact HasFiberDegZero.sum fun k _ ↦ HasFiberDegZero.mul (hinv_inl k)
    (hasFiberDegZero_baseDeriv l (fun x' ↦ cotangentLift_hasFiberDegZero_inl φ x' k) x)

end Papers.arxiv_1912_08742
